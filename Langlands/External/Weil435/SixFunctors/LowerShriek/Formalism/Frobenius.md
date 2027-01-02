# Frobenius

Module `Langlands.External.Weil435.SixFunctors.LowerShriek.Formalism.Frobenius`.

The proof computes both composition isomorphisms with explicit triangles of compactifications
(`AlgebraicGeometry.Compactification.Triangle.ofEndoLeft`,
`AlgebraicGeometry.Compactification.Triangle.ofEndoRight`), on which they reduce to the exchange
map of the square `t_X ≫ i = i ≫ t_Z` and to the composition isomorphisms of the pushforwards,
which are trivial up to the trivializations
(`CategoryTheory.ExchangeFormalism.exchange_of_triv`,
`CategoryTheory.ExchangeFormalism.pfComp'_inv_of_triv`).

## Selected declarations

- `AlgebraicGeometry.Compactification.Triangle.ofEndoRight` (definition)
- `AlgebraicGeometry.CompactSupportFormalism.map_shriekOfIsProperTriv_inv_app_comp_compIso_ofEndoLeft_hom_app` (theorem)
- `AlgebraicGeometry.CompactSupportFormalism.hcomp_inv_comp_whiskerLeft_comp_rightUnitor` (theorem)
- `AlgebraicGeometry.CompactSupportFormalism.hcomp_inv_comp_whiskerRight_comp_leftUnitor` (theorem)
- `AlgebraicGeometry.Compactification.withEndo` (definition)
- `AlgebraicGeometry.CompactSupportFormalism.shriekOfIsProperTriv_inv_app_comp_compIso_ofEndoRight_hom_app` (theorem)
- `AlgebraicGeometry.CompactSupportFormalism.compIso_inv_ofEndo` (theorem)
- `AlgebraicGeometry.CompactSupportFormalism.shriekOfIsProperTriv` (definition)
- `AlgebraicGeometry.Compactification.Triangle.ofEndoLeft` (definition)
- `AlgebraicGeometry.CompactSupportFormalism.lowerShriekTriv` (definition)
- `AlgebraicGeometry.CompactSupportFormalism.shriekIso_withEndo_trans_lowerShriekCongr` (theorem)
- `AlgebraicGeometry.CompactSupportFormalism.shriekOfIsProperTriv_inv_app` (theorem)
- `AlgebraicGeometry.CompactSupportFormalism.lowerShriekCompIso_inv_triv` (theorem)

## Local dependencies

- `Langlands.External.Weil435.CategoryTheory.ExchangeFormalism.Frobenius`

## Source

Adapted from [formal-arithmetic-geometry/weil-conjectures](https://github.com/formal-arithmetic-geometry/weil-conjectures/blob/87f502c3c4df317abcd36def111a6a5e41bb1cd3/WeilConjectures/SixFunctors/LowerShriek/Formalism/Frobenius.lean) at `87f502c3c4df317abcd36def111a6a5e41bb1cd3`. The file is covered by the Apache 2.0 terms in `licenses/NgoGeometry435`.
