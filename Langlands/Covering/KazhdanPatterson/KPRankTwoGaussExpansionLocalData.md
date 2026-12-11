# Local data of the rank-two Gauss sum expansion: levels, volumes and the argument

This module translates the hypotheses of `KPRankTwoWhittakerGaussExpansionStatement` on the levels, the measures and the argument `X = t₀ / t₁` into the local form used by the evaluation of the Jacquet factors.

- `ord_algebraMap_integer` and `exists_intValuation_eq_exp`: the order at `v` of a nonzero integer of `K`.
- `le_add_of_le_of_nonneg` is an auxiliary inequality in `WithTop ℤ`.
- `mem_idealAt_iff_lattice`: at a place of `S`, if the level ideal consists of the products `a z` with `a ∈ 𝔄` and `z ∈ 𝒪_v`, it is the lattice of order `e_v = idealOrder 𝔄 v`.
- `isUnit_one_add_of_lattice`: for `x` in a lattice of positive order, `1 + x` is a unit.
- `vol_zero_eq_one`: outside `S`, the Haar measure `μ_v` with `μ_v(𝒪_v) μ_v(𝒪_v^⊥) = 1` (`IsKPRankTwoSelfDualHaar`) gives the integers volume one, since `ψ_v` has conductor `𝒪_v` there.
- `valuation_le_one_of_argument`: if `X` satisfies the argument condition `IsKPRankTwoGaussArgument ψ 𝔄 X`, then `X` is integral outside `S`.
- `localAddChar_algebraMap_mul` and `localAddChar_eq_one_of_argument`: at a place of `S`, under the argument condition, `ψ_v` is trivial on the lattice of order `e_v + ord_v(X)`.
- `exists_of_not_argument`: if the argument condition fails, there are a finite place `v`, `a ∈ 𝔄` and `z ∈ 𝒪_v` with `ψ_v(X a z) ≠ 1`.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
