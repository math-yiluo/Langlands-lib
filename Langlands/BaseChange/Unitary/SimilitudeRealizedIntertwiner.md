# Geometric intertwining at the prescribed place

The realization of a local unramified similitude datum identifies the stable conjugacy predicates on the ordinary and upper groups with their matrix counterparts. It also identifies `IsSimilitudeStableNorm` with `IsNormOf`. These identifications apply to the particular equivalences constructed by `similitudeRealizedLocalComparison`.

## Transport of families

`SimilitudeModel.ambientChart` takes a unit of the product of matrix algebras to a unit of the ambient algebra of the involution. It assembles the matrices into one matrix over the coefficient product, changes coefficients entrywise, and applies the inverse matrix chart. In `intertwiner_iff_of_chart` the multiplier and matrix formulas allow a change of variables by this equivalence in the simultaneous intertwining equations.

`realizedBaseIntertwiner_iff` and `realizedUpperIntertwiner_iff` first use the affine criteria of `SimilitudeAffineIntertwiner`. The formulas for these two applications are the entry and multiplier calculations of `SimilitudeRealizedComparisonNaturality`. The upper calculation uses the scalar extension of the same adjoint chart. Each equivalence preserves the requirement that one conjugator work for the entire family.

## Stable fibres

Apply the family criterion to one pair. Inverting the conjugator converts the convention $c^{-1}pc=r$ on scheme points to left intertwining. This proves `realized_stablyConjugate_iff` and `realized_upper_stablyConjugate_iff`.

For `realized_stableNorm_iff`, the powers of the generator act by its iterates, so the ordered products on both sides agree under the upper comparison. The Weil unit agrees with base change. The multiplier of the ordered norm is the embedded scalar norm, and the scalar embedding is injective since the cyclic algebra has positive rank. Inverting the matrix conjugator exchanges the norm and base-change arguments to give the order used in `IsNormOf`.
