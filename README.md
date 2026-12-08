# A Lean 4 proof of Hardin's empirical recurrence and generating function for OEIS A297860

This repository contains a machine-checked proof, in Lean 4 with Mathlib, of
the empirical recurrence and the empirical generating function recorded in
[OEIS A297860](https://oeis.org/A297860), the number of n X 2 0..1 arrays with every element equal to 2, 3 or 4 king-move adjacent elements, with upper left element zero.

**This is a routine transfer-matrix result, not a research result and not
new mathematics.** It is the same row-by-row counting argument that Dev
Ambaram-Barth posted on OEIS on Nov 29 2026 for the sibling entries
[A297809](https://oeis.org/A297809) and [A297972](https://oeis.org/A297972).
The value of the formalization is that the formulas in A297860 are still
marked "Empirical" in the entry, and the proof is checked by Lean.

**The entry.** A297860 counts the n X 2 arrays of 0s and 1s in which every cell has exactly 2, 3 or 4 king-move neighbors with the same value as itself, and the upper left cell is 0
(king-move neighbors are the up to 5 cells at Chebyshev distance 1 inside the
array). The entry has offset 1 and starts 0, 1, 2, 5, 10, 25, 54, 125, 282, 641, ....

**The formulas proved.**

```text
Hardin (empirical):  a(n) = 3*a(n-2) + 4*a(n-3) + 2*a(n-4)
Barker (empirical g.f., Feb 21 2018):  x^2*(1 + 2*x + 2*x^2) / ((1 + x)*(1 - x - 2*x^2 - 2*x^3))
```

The recurrence is proved for every `n ≥ 5`, which is the first index
where it is defined (the entry gives no range). The generating function is
proved as the identity of formal power series over the rationals

```text
x^2 (1 + 2x + 2x^2) / ((1 + x)(1 - x - 2x^2 - 2x^3)) = Σ a(n) x^n
```

where the right-hand side is `Σ_{n≥1} a(n) x^n` (the `x^0` coefficient is 0,
because the sequence has offset 1). The Lean statement is `OEIS297860.full_result`
in `Proof.lean`.

**The argument.** Build the array row by row. Whether the cells of a row meet
the rule depends only on the row above it, the row itself, and the row below it.
So the state is the pair (row above, current row), where the row above is absent
for the first row: 5 × 4 = 20 states. Let `W(m, s)` be the number of ways to add
`m` more rows below state `s` so that every row from the current one down is
valid. Then `W(m+1, s)` is a sum of values `W(m, s')` over the successor states,
so any linear relation among `W(m+4, s), ..., W(m, s)` that holds for all 20
states at `m = 0` holds for every `m`. That finite identity,
`W(m+4, s) = 3 W(m+2, s) + 4 W(m+1, s) + 2 W(m, s)`, is checked by `decide +kernel`.
Since the upper left cell is 0, `a(m+1) = W(m, none, 00) + W(m, none, 01)`. The recurrence then follows, and the generating function follows
from the recurrence and the initial values `a(1..4) = 0, 1, 2, 5`.

**What this does and does not claim.** I have not found a
published proof of A297860 itself. The same method, with a different local
rule, is already on OEIS for A297809 and A297972 (Dev Ambaram-Barth, Nov 29 2026,
published Dec 6 2026). This proof is the same framework applied to a third rule,
so it should be presented as a routine result following that precedent, not
as new mathematics and not as a first.

## How to check the proof

Requirements: [elan](https://github.com/leanprover/elan) (Lean 4), about 10 GB
of disk for Mathlib, and a network connection for the first Mathlib cache
download.

```bash
lake exe cache get && lake build
```

This version of Lake (`v4.36.0-rc1`) has no `-j` flag. To limit CPU on a
shared machine, run `nice -n 15 env LEAN_NUM_THREADS=2 lake build`. The first
`import` may take a minute; after that the proof itself compiles quickly. A
warning about adding `module` to the start of the file is harmless and can
be ignored.

This project is pinned to Lean `v4.36.0-rc1` (`lean-toolchain`) and to Mathlib
commit `625d8914199bc567cca9b91f90e8e5afafa5ae51` (the `v4.36.0-rc1` tag),
recorded in `lakefile.toml` and `lake-manifest.json`.

The kernel should accept the proof with no `sorry`, no `admit`, no
`native_decide`, and no axioms beyond the standard ones:

```text
'OEIS297860.full_result' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The build prints that axiom list (`#print axioms OEIS297860.full_result` at the end
of `Proof.lean`). You can also run:

```bash
lake env lean Proof.lean
```

## Layout

- `Statement.lean`: the original reference statement (the definitions and
  the theorem `main`, with its proof left as `sorry`). It is not built by
  `lake`. `Proof.lean` contains the same definitions verbatim.
- `Proof.lean`: the proof of `OEIS297860.full_result`, whose statement is the
  theorem `main` in `Statement.lean`. This is the formalization written by Claude
  Code, chosen as the primary file. It contains a reusable `HardinNx2`
  namespace (the row-state counting framework, generic in the local rule)
  and the `OEIS297860` instance.
- `alternatives/codex/FULL_PROOF.lean`: a second formalization, which also
  compiles and proves the same statement (as `full_result`).

## Credit

The recurrence is by R. H. Hardin (Jan 07 2018). The generating function is by Colin Barker (Feb 21 2018). The
transfer-matrix argument for the sibling sequences A297809 and A297972 is by
Dev Ambaram-Barth (OEIS, Nov 29 2026). This Lean formalization is by Alexander
Sheppert with AI assistance (Claude Code, Codex), machine-checked in Lean 4 +
Mathlib. An Auditor review on December 7, 2026 confirmed that the statement
is faithful to the OEIS entry.

## License

This project is licensed under the Apache License 2.0, the same license as
Mathlib. See `LICENSE`.
