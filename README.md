# Bergelson–Moreira DC Set Counterexample

A formal disproof of Conjecture 6.5 of Bergelson and Moreira (2018), concerning sum–product configurations in doubly central sets.

## Main Theorem

There exists a doubly central set E of positive integers containing no configuration {x+y, xy} for any positive integers x and y.

The construction satisfies the original Stone–Čech ultrafilter definition of double centrality.

## Mathematical Contributions

- Explicit infinite prime-block construction.
- Complete exclusion of sum–product configurations.
- General sufficient criterion for double centrality.
- Extension to the integer-ring formulation.
- Unconditional formal proof in Lean 4.

## Repository Contents

| File | Description |
|---|---|
| `Bergelson_Moreira_DC_Set_Counterexample.pdf` | Complete mathematical proof |
| `DCSetCounterexample.lean` | Formal Lean development |

## Formal Verification

Verified using Lean 4.24.0 and Mathlib v4.24.0.

The complete development contains no `sorry`, `admit`, or custom axioms.

## Reference

V. Bergelson and J. Moreira, *Measure Preserving Actions of Affine Semigroups and {x+y, xy} Patterns*, Ergodic Theory and Dynamical Systems, 38(2), 2018.


