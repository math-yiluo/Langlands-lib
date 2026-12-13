# Inertia field of a finite Galois extension

For a finite Galois extension of nonarchimedean local fields `L/F`,
`Langlands.Ramification.Wintenberger.inertiaField F L` is the fixed field `U`
of the zeroth lower ramification group for the spectral valuation induced by
`LocalGalois.localNormedField F`. Normality of this subgroup gives
`inertiaField_isGalois`. When the given valuative relation on `L` extends
that on `F`, `inertiaField_index` and `inertiaField_topIndex` give the
ramification indices of the actual valuation rings of `U/F` and `L/U` as
one and `[L : U]`, respectively.

These are the fixed-field index formulas of
`FontaineWintenberger.Ramification.Fields.Inertia` transported to the given
local fields. `localField_isPerfectResidueLocalField` supplies the base field
hypothesis. Comparing the spectral norm with the given valuation order on
`L` and then restricting to `U` identifies the integer rings. The base case
uses `LocalGalois.localNormedField_integer`. The identifications commute with
the algebra maps on the nose, so `local_ramificationIdx_ringEquiv` transports
each index, using `intermediate_spectral_isDiscreteValuationRing` for `U`.
