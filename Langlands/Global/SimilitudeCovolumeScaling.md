# Common scaling of trace-compatible similitude covolumes

For two involutions of the same finite-dimensional simple rational algebra,
`AreTraceCompatible.exists_common_smul` shows that two trace-compatible pairs
of slice Haar measures differ by a common positive scalar.

The real trace density is multiplied by the Haar scale. The positive ratio
of the two common densities therefore determines the scale on each real slice
by `HasSliceTraceDensity.haar_eq`. At the finite places, the absolute trace Gram
determinants stay fixed when the measures are rescaled, and the finite
expressions are multiplied by the square of the Haar scale.
`AreFiniteCongruenceTraceCompatible.change_order` applies
`similitudeCongruenceVolumeOrderIndependence` to both groups to put the two
comparisons on a common full order. A common positive level then determines
the second finite Haar factor from the first using
`haar_eq_of_finiteCongruenceTraceVolume_eq`. The product of the real and finite
scales is the scale on the slice Haar measures, as seen on a compact rectangle
of positive mass.

`AreTraceCompatible.covolume_eq_iff` applies quotient measure scaling with
counting measure on the discrete rational subgroups. The common positive
factor cancels in the comparison of the total masses. Consequently a single
pair of trace-compatible Haar measures with equal quotient masses, expressed by
`HasEqualTraceCovolumes`, suffices to obtain the equality for all compatible
pairs.

For equal involutions, `AreTraceCompatible.measure_eq` identifies the real
factors by density uniqueness and the finite factors by applying the same
normalization at the common level with the same Lie lattice basis.
The slice product measures then agree, as do the quotient measures by
counting quotient uniqueness.
`AreTraceCompatible.covolume_eq_of_central_twist` applies this comparison
to a symmetric central unit. Its conjugation acts trivially, so the two
involutions agree. In particular every Hermitian twist of a commutative
simple rational algebra falls under this comparison.
