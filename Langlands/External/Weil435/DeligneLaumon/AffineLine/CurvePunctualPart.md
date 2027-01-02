# Curve Punctual Part

Module `Langlands.External.Weil435.DeligneLaumon.AffineLine.CurvePunctualPart`.

For `eq_zero_of_support_finite_of_isLisse`, let `V₀` be the complement of the support of `G`.
Every point of the geometric fibre `Ū` specializes from a generic point of `Ū`, which lies over
a generic point of `X` (the projection `X̄ ⟶ X` is flat), hence in `V₀`. The adjoint
`j̄^* G ⟶ N` therefore vanishes on `Ū ∩ V̄₀`, so it vanishes since `N` is lisse
(`AlgebraicGeometry.ProEtale.IsAdicLisseSheaf.eq_zero_of_adicUpperStar_map_eq_zero`).

## Selected declarations

- `AlgebraicGeometry.finite_setOf_notMem_of_dense` (theorem)
- `isClosed_singleton_of_genericPoints_subset` (theorem)
- `IsOpen.finite_compl_of_genericPoints_subset` (theorem)
- `AlgebraicGeometry.not_isClosed_singleton_of_mem_genericPoints` (theorem)
- `AlgebraicGeometry.WeilSheaf.support_finite_of_isZero_upperStar_of_dense` (theorem)

## Source

Adapted from [formal-arithmetic-geometry/weil-conjectures](https://github.com/formal-arithmetic-geometry/weil-conjectures/blob/87f502c3c4df317abcd36def111a6a5e41bb1cd3/WeilConjectures/DeligneLaumon/AffineLine/CurvePunctualPart.lean) at `87f502c3c4df317abcd36def111a6a5e41bb1cd3`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
