# Nonvanishing with a compact-finite archimedean component

The separation of the finite Whittaker coefficient in Kazhdan and Patterson,
*Metaplectic forms*, Corollary II.2.4 (pp. 121–122), needs a local Jacquet
factor that is nonzero at the point of division. This module supplies one
when the available sections must be compact-finite.

For positive rank the standard vector given by `complexJacquetNonzero`
has nonzero continued value at the identity for the prescribed exponents,
angular weights, entry Haar measure and nonzero additive scale.
`kpComplexProfileFlatFamily` varies the exponents by `transferProfile`.
The comparison `kFiniteFunctions_kpComplexCharacterFamily` identifies the
standard module of compact-finite vectors with the required principal
series subspace. The transfer preserves the restriction to the unitary
group, so the resulting family satisfies `IsKPComplexKFiniteFlatFamily`.

`exists_kpComplexKFiniteFlatFamily_openCellIntegral_ne_zero` evaluates the
canonical Jacquet family of this compact profile at the identity.
`canonicalJacquetFamily_properties` gives both entire dependence and
agreement with the open-cell integral on the strict chamber. At the
prescribed exponents this evaluation is definitionally the continued
value used to choose the vector. The vector itself is nonzero by linearity,
and transfer back to the original parameter fixes it.

`exists_kpComplexKFiniteFlatFamily_continuation_ne_zero` uses scale $-1$
and `complexStandardMeasure`. The change of coordinates in
`kpComplexCoordinateJacquetIntegral_eq_openCellIntegral` gives agreement
with the coordinate integral on the strict chamber. In rank zero the
smooth witness from `KPFiniteWhittakerContinuationReduction` suffices
because the group has a single element and all its functions are
compact-finite. Finally, `exists_kpComplexKFiniteFlatFamily_jacquetIntegral_ne_zero`
specializes the agreement to a strictly dominant parameter. Only the
continued value is asserted to be nonzero at a general parameter.
