# Portable source goals

A goal captured by `frontend.process` can refer to a helper added while
elaborating the source file. The REPL exports such a goal over its own
environment, so a fresh process with the same imports can load the seed
without those declarations.

The translator leaves destination constants in place. It expands a missing
constant only if both the command prefix and the capture context contain it
and it is a safe, transparent kernel definition, not compiler data. It
instantiates the kernel value's universe parameters at the use site and
audits the declared type and value. A structurally recursive helper can be
exported by expanding to existing recursors, without evaluating the recursion
on a concrete input. Source-only axioms, theorems, opaque or unsafe
definitions, and dependency paths containing `sorryAx` are not exportable.
The `sorry` that marks the captured goal is not itself a dependency.

For a changed statement, the translator closes it over its ordered locals,
checks it in the destination, and checks definitional equality in the
captured environment. The retained goal and its response use the same
translated expressions. Expression traversal follows the existing command
budget and is also size-bounded; changed responses have a serialized size
limit. Rejected dependencies and size limits use the existing frontend
failure envelope, bounded stderr diagnostic, and transaction rollback.
Unchanged goals keep their previous wire representation.

Run the native smoke, replay, kernel certificate, and negative tests with:

```sh
lake build repl
lake env python3 scripts/test_portable_source_export.py
```

Pass `--baseline /path/to/unpatched/repl` to compare wire output and reproduce
the pre-patch failure. With the pinned compiled Mathlib also on `LEAN_PATH`,
use `--putnam-dir /path/to/PutnamBench/lean4/src` at PutnamBench revision
`8aaccf8c40e0db1e69a3c808166d9d09b0109703` for the two helper cases and the
admitted-answer rejection case. The harness normally reconstructs the
seed from the REPL pretty fields. For `putnam_2008_b6` it uses an
explicitly typed seed to preserve the integer subtraction: Lean checks
definitional equality against the closed captured statement before the
seed is sent to a fresh REPL. This is a native regression, separate from
validation with the unchanged application's installed client and renderer.
