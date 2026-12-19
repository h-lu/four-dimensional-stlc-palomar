# Four-dimensional STLC — Palomar entry for Theorem 1.1

This repository is a module-compatible distribution of the [audited Lean release](https://github.com/h-lu/four-dimensional-stlc-counterexample/tree/lean-thm1.1-v1.0.0) for [Theorem 1.1 of Haibo Lu's preprint](https://doi.org/10.5281/zenodo.25391005). The original paper is not relicensed here. Apache-2.0 applies to the Lean code in this distribution.

`Challenge.lean` states the fixed polynomial system, bounded measurable controls, reachable set, section obstruction and full finite-order quantifier. It uses only Mathlib imports. Its unproved theorem is the intentional challenge interface, never a dependency of the solution. `Solution.lean` calls the formal proofs of the base system's small-time local controllability and of the perturbed systems' loss of controllability. The solution uses only `propext`, `Classical.choice`, and `Quot.sound`.

Theorem 1.2 on sharp rates and Corollary 1.3 on finite switching are not included.
