# Torus commutators, coroot words and integral levels in the rank-two Weil cover

This module specializes the generic lemmas of `KPRankTwoGaussExpansionLocalAlgebra` to the local covers of the adelic cocycle datum `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 …` of the Kazhdan–Patterson cover with `c = 0`. The coefficient group is `rootsOfUnity n K`, and the Steinberg defects are the inverse Weil Hilbert symbols.

- `degree_ne_zero` and `coefficient_pow`: `n` is invertible in each completion, and the coefficients are killed by `n`.
- `pairing_swap` and `torus_commutator`: the commutator of two elements over diagonal matrices `diag(a₀, a₁)` and `diag(b₀, b₁)` is the central element given by the Hilbert pairing of the entries, as for the cocycle of p. 41 of Kazhdan–Patterson with `c = 0`.
- `coroot hζ hc ρ hJ s hs v a` is the canonical coroot word over `diag(a, a⁻¹)` at the place `v`. `coroot_defect` and `coroot_mul` give its defect, the inverse pairing, from the Library's coroot defect formula.
- `diagLift_eq`: `W(-c) W(1)` is the coroot word at `c` times the central symbol `H(-1, c)`. `diagLift_pow`: on an `n`-th power, `W(-aⁿ) W(1)` is the root power element of the coroot word at `a`, as in `WeilHilbertSymbol.kpLocalCorootLift_rootPower`.
- `mem_exponentMod_ker_of_pairing`: at a tame finite place, an element that pairs trivially with every local unit has valuation exponent divisible by `n` (nondegeneracy of the tame symbol). `mapPlaceUnit_mem_exponentMod_ker` and `mapPlaceUnit_mem_units` treat field elements of valuation one.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
