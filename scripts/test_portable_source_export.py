#!/usr/bin/env python3
"""Exercise portable source goals through the native REPL and a fresh process."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
REPL = ROOT / ".lake/build/bin/repl"
HELPERS = """def seedHelper (n : Nat) := n + 1
def seedOuter (n : Nat) := seedHelper n
"""
SOURCE = HELPERS + "theorem exported (n : Nat) : seedOuter n = n + 1 := by sorry"
RECURSIVE = """def seedTower : Nat → Nat → Nat
  | _, 0 => 1
  | b, m + 1 => b ^ seedTower b m
example (n : Nat) : seedTower 2 n = seedTower 2 n := sorry
"""
BINDER = """def seedCarrier.{u} (α : Type u) := α
def seedValue.{u} {α : Type u} (a : α) : seedCarrier α := a
example {α : Type u} (a : seedCarrier α) : True := by
  let b := seedValue a
  change b = a → True
  sorry
"""
# The source goal has both Nat and Int arithmetic. Its pretty form can
# omit the coercions inside abs, so re-elaboration can look for AddGroup Nat.
# Check this closed spelling against the captured goal before replaying it.
PUTNAM_2008_B6_SEED = """∀ (n k : Nat) (_ : n > 0 ∧ k > 0),
  Odd (Set.ncard {s : Equiv.Perm (Fin n) |
    ∀ i : Fin n, |((s i : Fin n) : Int) - (i : Int)| ≤ (k : Int)}) ↔
  (Nat.ModEq (2 * k + 1) n 0 ∨ Nat.ModEq (2 * k + 1) n 1)"""

OPTIONS = ("options.set", {"printExprAST": True, "printExprModelAST": True})


def call(*commands, repl=REPL, imports=("Init",), launch=()):
    requests = "".join(f"{command} {json.dumps(payload, ensure_ascii=False)}\n"
                       for command, payload in commands)
    proc = subprocess.run([str(repl), *imports, *launch], input=requests,
                          text=True, capture_output=True, timeout=180, cwd=ROOT)
    ready, *lines = proc.stdout.splitlines()
    assert ready == "ready.", (ready, proc.stderr)
    return [json.loads(line) for line in lines], proc


def frontend(source):
    return "frontend.process", {"file": source, "sorrys": True, "invocations": False}


def captured(response):
    goals = [g for unit in response["units"] for g in unit["goals"]]
    assert len(goals) == 1, response
    return goals[0]


def rendered_seed(goal):
    # Native pretty-field stand-in, not the separately installed application's
    # model-expression renderer. Preserve binder kind and let value.
    seed = goal["target"]["pp"]
    delimiters = {":explicit": ("(", ")"), ":implicit": ("{", "}"),
                  ":strict-implicit": ("⦃", "⦄"), ":instance": ("[", "]")}
    for var in reversed(goal["vars"]):
        name, typ = var["userName"], var["type"]["pp"]
        if var["isLet"]:
            seed = f"let {name} : ({typ}) := ({var['value']['pp']}); ({seed})"
        else:
            left, right = delimiters[var.get("binderRole", ":explicit")]
            seed = f"∀ {left}{name} : ({typ}){right}, ({seed})"
    return seed


def successful():
    (options, response, lookup), source = call(OPTIONS, frontend(SOURCE),
                                                  ("goal.start", {"expr": "seedOuter 0 = 1"}))
    assert source.returncode == 0 and not source.stderr, source.stderr
    goal = captured(response)
    for field in ("pp", "sexp", "modelSexp"):
        assert all(name not in goal["target"][field] for name in ("seedHelper", "seedOuter"))
    assert lookup["error"], lookup
    seed = rendered_seed(goal)
    (start, solved, certificate, printed), replay = call(
        ("goal.start", {"expr": seed}),
        ("goal.tactic", {"stateId": 0, "tactic": "intro n; rfl"}),
        ("goal.certify", {"stateId": 1}), ("goal.print", {"stateId": 1}),
    )
    assert replay.returncode == 0 and start["stateId"] == 0 and solved["nextStateId"] == 1
    assert certificate["status"] == "certified" and not certificate["receipt"]["auxiliary"], certificate
    proof = printed["root"]["pp"]
    with tempfile.TemporaryDirectory() as work:
        source_file = Path(work) / "Check.lean"
        source_file.write_text(HELPERS + "theorem replayed (n : Nat) : seedOuter n = n + 1 :=\n"
                               f"  (({proof}) n)\n", encoding="utf-8")
        subprocess.run(["lean", str(source_file)], check=True, cwd=work)

    (options, first, second, recursive, binder), proc = call(
        OPTIONS, frontend(SOURCE), frontend(SOURCE.replace("n + 1", "n + 2")),
        frontend(RECURSIVE), frontend(BINDER),
    )
    assert proc.returncode == 0, proc.stderr
    assert captured(first)["target"]["sexp"] != captured(second)["target"]["sexp"]
    recurrence = captured(recursive)
    assert "Nat.brecOn" in recurrence["target"]["sexp"]
    assert "seedTower" not in recurrence["target"]["modelSexp"]
    local = captured(binder)
    assert {"a", "b"} <= {var["userName"] for var in local["vars"]}
    assert "seedCarrier" not in json.dumps(local) and "seedValue" not in json.dumps(local)
    assert any(var["isLet"] for var in local["vars"]), local
    for goal, levels in ((recurrence, []), (local, ["u"])):
        (result,), proc = call(("goal.start", {"expr": rendered_seed(goal), "levels": levels}))
        assert proc.returncode == 0 and result.get("stateId") == 0, result


def rejected():
    cases = [
        ("axiom seedAx : Nat\nexample : seedAx = 0 := sorry", "seedAx", "source-only axiom"),
        ("opaque seedOpaque : Nat := 0\nexample : seedOpaque = 0 := sorry", "seedOpaque", "opaque"),
        ("unsafe def seedUnsafe : Nat := 0\nunsafe def seedUse : seedUnsafe = 0 := sorry",
         "seedUnsafe", "unsafe"),
        ("noncomputable abbrev seedHole : Nat := sorry\n"
         "noncomputable def seedTransitive := seedHole\n"
         "example : seedTransitive = 0 := sorry\ndef seedLater := 0",
         "seedHole", "sorryAx"),
    ]
    for source, name, reason in cases:
        # This command has an earlier valid capture and then a rejected one;
        # the transaction must not publish a partial frontend response.
        (result,), proc = call(frontend("example : True := sorry\n" + source), ("stat", {}))
        assert proc.returncode != 0 and result == {
            "error": "internal", "desc": "Unexpected REPL command failure",
            "recovery": "session-unusable",
        }, (result, proc.stderr)
        diagnostic = json.loads(proc.stderr.splitlines()[0])
        assert diagnostic["phase"] == "observe", diagnostic
        assert name in diagnostic["detail"] and reason in diagnostic["detail"], diagnostic


def bounded():
    wide = "def seedWide0 (n : Nat) := n\n" + "".join(
        f"def seedWide{i} (n : Nat) := seedWide{i-1} n + seedWide{i-1} n\n"
        for i in range(1, 17)
    ) + "example (n : Nat) : seedWide16 n = n := sorry"
    (result,), proc = call(frontend(wide), ("stat", {}), launch=("--maxHeartbeats=1000000",))
    assert proc.returncode != 0 and result["recovery"] == "session-unusable"
    record = json.loads(proc.stderr.splitlines()[0])
    assert record["phase"] == "observe" and "expression size limit" in record["detail"], record


def putnam_cases(directory, baseline):
    # Run with the pinned Mathlib on LEAN_PATH. The subprocess already imports
    # Mathlib, so remove the redundant header from the inline source request.
    fixtures = [
        ("putnam_1997_b5", "tetration", True),
        ("putnam_2008_b6", "klimited", True),
        ("putnam_1963_a3", "putnam_1963_a3_solution", False),
    ]
    for theorem, helper, supported in fixtures:
        path = directory / f"{theorem}.lean"
        header, sep, source = path.read_text(encoding="utf-8").partition("\n")
        assert sep and header.strip() == "import Mathlib", path
        imports = ("Mathlib",)
        if baseline:
            (old,), proc = call(frontend(source), repl=baseline, imports=imports)
            assert old["error"] == "internal" and f"unknown constant '{helper}'" in proc.stderr
        commands = [OPTIONS, frontend(source)]
        typed_seed = PUTNAM_2008_B6_SEED if theorem == "putnam_2008_b6" else None
        if typed_seed is not None:
            # This fixture has one captured goal, state 0. Revert the local
            # context so Lean checks the entire closed statement, not just
            # the target with its binders already assumed.
            commands.append(("goal.tactic", {
                "stateId": 0,
                "tactic": f"revert n k hnk; change {typed_seed}",
            }))
        (_, response, *checks), proc = call(*commands, imports=imports)
        if not supported:
            assert proc.returncode != 0 and response["error"] == "internal"
            assert helper in proc.stderr and "sorryAx" in proc.stderr, proc.stderr
            print(f"{theorem}: source answer placeholder rejected")
            continue
        assert proc.returncode == 0, proc.stderr
        goal = captured(response)
        assert helper not in json.dumps(goal), goal
        if typed_seed is not None:
            assert [unit["goalStateId"] for unit in response["units"] if unit["goals"]] == [0]
            (equivalent,) = checks
            assert "nextStateId" in equivalent, (theorem, equivalent)
            assert not equivalent["hasSorry"] and not equivalent["hasUnsafe"], (theorem, equivalent)
        seed = typed_seed if typed_seed is not None else rendered_seed(goal)
        (replay,), proc = call(("goal.start", {"expr": seed}), imports=imports)
        assert proc.returncode == 0 and replay.get("stateId") == 0, (theorem, replay)
        print(f"{theorem}: native capture and fresh-session replay passed")


def baseline_compatibility(baseline):
    ordinary = "theorem smoke {α : Type u} (a : α) : a = a := by sorry"
    commands = (("protocol.describe", {}), OPTIONS, frontend(ordinary))
    _, old = call(*commands, repl=baseline)
    _, new = call(*commands)
    assert new.stdout == old.stdout, (old.stdout, new.stdout)
    for fixture, missing in ((SOURCE, "seedOuter"), (RECURSIVE, "seedTower")):
        (result,), proc = call(frontend(fixture), repl=baseline)
        assert result["error"] == "internal" and f"unknown constant '{missing}'" in proc.stderr


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path)
    parser.add_argument("--putnam-dir", type=Path)
    args = parser.parse_args()
    if args.baseline:
        baseline_compatibility(args.baseline.resolve())
    successful()
    rejected()
    bounded()
    if args.putnam_dir:
        putnam_cases(args.putnam_dir.resolve(), args.baseline and args.baseline.resolve())
    print("portable source export: passed")
