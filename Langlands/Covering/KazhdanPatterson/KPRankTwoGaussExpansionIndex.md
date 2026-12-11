# The index of the rational power center in the rational inducing torus

The finite Whittaker coefficient sums over the quotient by the rational power center `P = kpRationalPowerCenterTorus D₀ 0 σ₀`, while the terms are invariant under the larger group `Q = rationalTorus D₀ S σ₀`. This module computes `[Q : P]`, the factor `[U : Uₙ(𝔄)]` of Theorem II.3.3 of Kazhdan–Patterson.

- `diag_injective_ring` and `rational_diagonalMatrixUnits`: the adelic image of a rational diagonal matrix is the diagonal matrix of the principal ideles.
- `first_mem_unitsPow`: the first coordinate of a point of `Q` is an `n`-th power at the places of `S`.
- `mem_rationalPowerCenter_iff`, `swap_mem_rationalPowerCenter`, `mem_rationalPowerCenter_of_mem_unitsPow` and `mem_unitsPow_of_mem_rationalPowerCenter`: `P` consists of the tuples whose two coordinates are `n`-th powers in `K`.
- `secondClass` is the class of the second coordinate of a point of `Q` modulo `n`-th powers. `ker_secondClass` shows its kernel is `P`, and `range_secondClass` shows its range is the image of the `S`-units. Both use the rational intersection formula `kpRankTwoWhittakerRationalIntersection`.
- `sUnitClass` and `unitClass` are the classes of `S`-units and of units of `R[S]` modulo `n`-th powers. `range_unitClass` and `ker_unitClass`: the kernel of `unitClass` is `kpGaussModulusUnits S n`, the units of `R[S]` that are `n`-th powers in `K`.
- `index_ker_sUnitClass_ne_zero`: the `S`-units have finitely many classes modulo `n`-th powers (finite generation of the `S`-units, from `KPStarSectionSelmerSupport`).
- `relIndex_rationalPowerCenter`: `P.relIndex Q = (kpGaussModulusUnits S n).index`, and this index is nonzero.

## Reference

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publications Mathématiques de l'IHÉS 59 (1984), §II.3, pp. 128–140 (literature ID `kazhdan-patterson-1984-metaplectic-forms`). [Numdam](https://www.numdam.org/item/PMIHES_1984__59__35_0/)
