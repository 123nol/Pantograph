import Lean.Meta
import Pantograph.DeclarationAudit

open Lean

namespace Pantograph.Frontend

namespace MetaTranslate

structure Context where
  sourceMCtx : MetavarContext := {}
  sourceLCtx : LocalContext := {}
  sourceEnv? : Option Environment := none
  prefixEnv? : Option Environment := none

abbrev FVarMap := HashMap FVarId FVarId

structure State where
  -- Stores mapping from old to new mvar/fvars
  mvarMap: HashMap MVarId MVarId := {}
  fvarMap: HashMap FVarId FVarId := {}
  expanded : Nat := 0
  exportNodes : Nat := 0

/-
Monadic state for translating a frozen meta state. The underlying `MetaM`
operates in the "target" context and state.
-/
abbrev MetaTranslateM := ReaderT Context StateRefT State MetaM

def getSourceLCtx : MetaTranslateM LocalContext := do pure (← read).sourceLCtx
def getSourceMCtx : MetaTranslateM MetavarContext := do pure (← read).sourceMCtx
def addTranslatedFVar (src dst: FVarId) : MetaTranslateM Unit := do
  modifyGet λ state => ((), { state with fvarMap := state.fvarMap.insert src dst })
def addTranslatedMVar (src dst: MVarId) : MetaTranslateM Unit := do
  modifyGet λ state => ((), { state with mvarMap := state.mvarMap.insert src dst })

def saveFVarMap : MetaTranslateM FVarMap := do
  return (← get).fvarMap
def restoreFVarMap (map: FVarMap) : MetaTranslateM Unit := do
  modifyGet λ state => ((), { state with fvarMap := map })
def resetFVarMap : MetaTranslateM Unit := do
  modifyGet λ state => ((), { state with fvarMap := {} })

private def unsupported (name : Name) (reason : String) : MetaTranslateM α :=
  throwError "Cannot export source dependency {(toString name).take 256}: {reason}"

/-- Count occurrences, not shared heap nodes: the serialized expression is a tree.
    Also keep polling the enclosing command's heartbeat and recursion limits. -/
private def chargeExportNode : MetaTranslateM Unit := do
  Core.checkSystem "frontend-portable-export"
  let state ← get
  if state.exportNodes >= 100000 then
    throwError "Portable frontend export exceeds the expression size limit"
  modify fun s => { s with exportNodes := s.exportNodes + 1 }

/-- Expand kernel values only, leaving destination constants untouched. No
    reduction on concrete inputs is needed for a recursor-based definition. -/
private partial def expand (source dest : Environment) (active : List Name)
    (expr : Expr) : MetaTranslateM Expr := withIncRecDepth do
  chargeExportNode
  match expr with
  | .const name levels =>
    if name == ``sorryAx then
      unsupported (active.head?.getD name) "definition depends on an admission (sorryAx)"
    else if let some info := dest.find? name then
      if info.isUnsafe then unsupported name "unsafe destination dependency"
      else pure expr
    else
      if active.contains name then unsupported name "cyclic definition dependency"
      let some info := source.find? name | unsupported name "not available at the capture point"
      let prefixEnv := (← read).prefixEnv?.getD source
      unless prefixEnv.contains name && (source.getModuleIdxFor? name).isNone do
        unsupported name "not a declaration introduced by the source prefix"
      if isCompilerRepresentation source dest name then
        unsupported name "compiler-only declaration"
      let .defnInfo d := info | unsupported name (match info with
        | .axiomInfo _ => "source-only axiom"
        | .opaqueInfo _ => "source-only opaque declaration"
        | .thmInfo _ => "source-only theorem"
        | _ => "not a transparent kernel definition")
      unless d.safety == .safe do unsupported name "unsafe or partial definition"
      if d.type.hasFVar || d.type.hasMVar || d.type.hasLooseBVars ||
         d.value.hasFVar || d.value.hasMVar || d.value.hasLooseBVars then
        unsupported name "definition contains an unresolved obligation"
      unless d.levelParams.length == levels.length do
        unsupported name "incorrect universe arity"
      let active := name :: active
      -- Audit the declared type too: a dependency erased from the value is
      -- still a dependency of the declaration being exported.
      discard <| expand source dest active (d.type.instantiateLevelParams d.levelParams levels)
      expand source dest active (d.value.instantiateLevelParams d.levelParams levels)
  | .app fn arg =>
    let fn' ← expand source dest active fn
    let arg' ← expand source dest active arg
    -- Contract the redex introduced by inlining an applied helper, without
    -- unfolding a destination recursor or reducing an input numeral.
    if let .lam _ _ body _ := fn' then
      unless fn.isLambda do return body.instantiate1 arg'
    return .app fn' arg'
  | .lam n t b bi => return .lam n (← expand source dest active t) (← expand source dest active b) bi
  | .forallE n t b bi => return .forallE n (← expand source dest active t) (← expand source dest active b) bi
  | .letE n t v b nd =>
    return .letE n (← expand source dest active t) (← expand source dest active v)
      (← expand source dest active b) nd
  | .mdata d b => return .mdata d (← expand source dest active b)
  | .proj n i b =>
    unless dest.contains n do unsupported n "projection type is not in the destination"
    return .proj n i (← expand source dest active b)
  | _ => pure expr

private partial def chargeExpandedTree (expr : Expr) : MetaTranslateM Unit := withIncRecDepth do
  chargeExportNode
  match expr with
  | .app a b | .lam _ a b _ | .forallE _ a b _ => chargeExpandedTree a; chargeExpandedTree b
  | .letE _ t v b _ => chargeExpandedTree t; chargeExpandedTree v; chargeExpandedTree b
  | .mdata _ b | .proj _ _ b => chargeExpandedTree b
  | _ => pure ()

private def expandMissing (expr : Expr) : MetaTranslateM Expr := do
  let dest ← getEnv
  if let some name := expr.getUsedConstants.find? (fun n => !dest.contains n) then
    let some source := (← read).sourceEnv? | unsupported name "source environment unavailable"
    let expanded ← expand source dest [] expr
    chargeExpandedTree expanded
    modify fun s => { s with expanded := s.expanded + 1 }
    return expanded
  return expr

private def closeStatement (lctx : LocalContext) (target : Expr) : MetaM Expr := do
  Meta.withLCtx lctx #[] do
    let locals := lctx.foldl (fun xs decl => xs.push decl.toExpr) (#[] : Array Expr)
    instantiateMVars (← Meta.mkForallFVars locals target (usedLetOnly := false))

/-- Compare statements in the captured environment, not the final file
    environment. Do not keep any meta assignments made during the check. -/
private def checkStatements (srcLCtx dstLCtx : LocalContext) (src dst : Expr)
    (expandedBefore : Nat) : MetaTranslateM Unit := do
  if (← get).expanded == expandedBefore then return
  let closedDst ← closeStatement dstLCtx dst
  if closedDst.hasFVar || closedDst.hasMVar || closedDst.hasLooseBVars then
    throwError "Portable frontend export has unresolved obligations in its closed destination statement"
  Meta.check closedDst
  let ctx ← read
  let some source := ctx.sourceEnv? | throwError "Portable frontend export has no source environment"
  let compare : MetaM Bool := withoutModifyingState <| withEnv source <| Meta.withMCtx ctx.sourceMCtx do
    let closedSrc ← closeStatement srcLCtx src
    if closedSrc.hasFVar || closedSrc.hasMVar || closedSrc.hasLooseBVars then
      return false
    -- The smart unfolding equations can get stuck on a variable even when
    -- delta reduction to the kernel recursor is definitionally equal.
    withOptions (·.setBool `smartUnfolding false) <| Meta.withTransparency .all <|
      Meta.isDefEq closedSrc closedDst
  let checked ← compare
  unless checked do
    throwError "Portable frontend export is not definitionally equivalent to the closed source statement"

mutual
private partial def translateExpr (srcExpr: Expr) : MetaTranslateM Expr := do
  let sourceMCtx ← getSourceMCtx
  let (srcExpr, _) := instantiateMVarsCore (mctx := sourceMCtx) srcExpr
  let srcExpr ← expandMissing srcExpr
  let result ← Core.transform srcExpr λ e => do
    let state ← get
    match e with
    | .fvar fvarId =>
      let .some fvarId' := state.fvarMap.find? fvarId | panic! s!"FVar id not registered: {fvarId.name}"
      assert! (← getLCtx).contains fvarId'
      return .done $ .fvar fvarId'
    | .mvar mvarId => do
      assert! !(sourceMCtx.dAssignment.contains mvarId)
      assert! !(sourceMCtx.eAssignment.contains mvarId)
      match state.mvarMap.find? mvarId with
      | .some mvarId' => do
        return .done $ .mvar mvarId'
      | .none => do
        -- Entering another LCtx, must save the current one
        let fvarMap ← saveFVarMap
        let mvarId' ← translateMVarId mvarId
        restoreFVarMap fvarMap
        return .done $ .mvar mvarId'
    | _ => return .continue
  Meta.check result
  return result

partial def translateLocalInstance (srcInstance: LocalInstance) : MetaTranslateM LocalInstance := do
  return {
    className := srcInstance.className,
    fvar := ← translateExpr srcInstance.fvar
  }
partial def translateLocalDecl (srcLocalDecl: LocalDecl) : MetaTranslateM LocalDecl := do
  let fvarId ← mkFreshFVarId
  addTranslatedFVar srcLocalDecl.fvarId fvarId
  match srcLocalDecl with
  | .cdecl index _ userName type bi kind => do
    --IO.println s!"[CD] {userName} {toString type}"
    return .cdecl index fvarId userName (← translateExpr type) bi kind
  | .ldecl index _ userName type value nonDep kind => do
    --IO.println s!"[LD] {toString type} := {toString value}"
    return .ldecl index fvarId userName (← translateExpr type) (← translateExpr value) nonDep kind

partial def translateLCtx : MetaTranslateM LocalContext := do
  resetFVarMap
  let lctx ← MonadLCtx.getLCtx
  assert! lctx.isEmpty
  (← getSourceLCtx).foldlM (λ lctx srcLocalDecl => do
    let localDecl ← Meta.withLCtx lctx #[] do
      translateLocalDecl srcLocalDecl
    pure $ lctx.addDecl localDecl
  ) lctx

partial def translateMVarId (srcMVarId: MVarId) : MetaTranslateM MVarId := do
  if let .some mvarId' := (← get).mvarMap.find? srcMVarId then
    return mvarId'
  let mvar ← Meta.withLCtx .empty #[] do
    let srcDecl := (← getSourceMCtx).findDecl? srcMVarId |>.get!
    withTheReader Context (λ ctx => { ctx with sourceLCtx := srcDecl.lctx }) do
      let expandedBefore := (← get).expanded
      let lctx' ← translateLCtx
      let localInstances' ← Meta.withLCtx lctx' #[] <| srcDecl.localInstances.mapM translateLocalInstance
      Meta.withLCtx lctx' localInstances' do
        let target' ← translateExpr srcDecl.type
        checkStatements srcDecl.lctx lctx' srcDecl.type target' expandedBefore
        Meta.mkFreshExprMVar target' srcDecl.kind srcDecl.userName
  addTranslatedMVar srcMVarId mvar.mvarId!
  return mvar.mvarId!
end

def translateMVarFromTermInfo (termInfo : Elab.TermInfo) (context? : Option Elab.ContextInfo)
    : MetaTranslateM MVarId := do
  withTheReader Context (λ ctx => { ctx with
    sourceMCtx := context?.map (·.mctx) |>.getD {},
    sourceLCtx := termInfo.lctx,
    sourceEnv? := context?.map (·.env),
  }) do
    let type := termInfo.expectedType?.get!
    let expandedBefore := (← get).expanded
    let lctx' ← translateLCtx
    let mvar ← Meta.withLCtx lctx' #[] do
      let type' ← translateExpr type
      checkStatements termInfo.lctx lctx' type type' expandedBefore
      Meta.mkFreshExprSyntheticOpaqueMVar type'
    return mvar.mvarId!


def translateMVarFromTacticInfoBefore (tacticInfo : Elab.TacticInfo) (context? : Option Elab.ContextInfo)
    : MetaTranslateM (List MVarId) := do
  withTheReader Context (λ ctx => { ctx with
      sourceMCtx := tacticInfo.mctxBefore,
      sourceEnv? := context?.map (·.env) }) do
    tacticInfo.goalsBefore.mapM translateMVarId


end MetaTranslate

export MetaTranslate (MetaTranslateM)

end Pantograph.Frontend
