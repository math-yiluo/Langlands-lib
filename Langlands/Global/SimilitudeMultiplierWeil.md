# Weil factorization over the multiplier quotient

Let $Q$ be `sliceMultiplierQuotient` for a second-kind involution on a
finite-dimensional simple rational algebra. Let $\Delta$ be its subgroup
`rationalMultiplierImage`. The definition `multiplierMeasurableSpace` equips
$Q$ with the Borel σ-algebra of the quotient topology. Fix a Haar measure on
$Q$. For each of the original
slice and its Hermitian twist, take a Haar measure and a compatible quotient
measure for counting measure on the rational slice subgroup.

`sliceMultiplier_covolume_factorizations` produces a **single** compatible
counting quotient measure on $\Delta\backslash Q$. For each slice, it also
produces a kernel Haar measure with the Weil normalization and a compatible
counting quotient measure for the rational subgroup in the kernel. In each
case the slice quotient mass is the kernel quotient mass times the mass of
$\Delta\backslash Q$. The equalities use extended nonnegative real masses
and require no cancellation or finiteness assumption.

This follows by applying `OpenImageKernelWeilData.measure_univ` twice.
`hasOpenRationalImage_sliceMultiplierMap` and
`hasOpenRationalImage_twistSliceMultiplierMap` give continuity, openness,
the rational image in each range and coverage of the rational cosets.
Discreteness of $\Delta$ lets `compatibleMeasureExists_counting` supply the
common measure before either application.
