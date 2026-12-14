# The adelic orbit has full measure on each rational level

Let $B$ be a finite-dimensional simple rational algebra in which every
nonzero element is invertible. Let $\sigma$ be an involution of the second
kind and $a$ an invertible symmetric coefficient. Use real Haar measures
as in `frameMeasure` and a finite fiber family satisfying
`IsNormalizedFrameFamily` for the chosen bases and measures.

For every rational symmetric level $i$, including zero,
`IsNormalizedFrameFamily.ae_finiteFrameOrbit` puts almost every point
of the finite fiber in the orbit of `frameRepresentative` under the
finite-adelic isometry group. The proof uses `ae_level` to obtain the
pairing value and `ae_isCoprime_pair_det` for the two regular determinants.
The second-kind and division hypotheses supply a central skew unit by
`exists_skew_baseChange_unit`. The isometry of `exists_frameUnitary_middle`
now moves the point into the middle-unit chart without changing its level.
Inside that chart `exists_extendedFrameUnitary_of_middle` supplies transport
by inverse evaluation. Composing with the inverse of the first isometry
recovers the original point.

`IsNormalizedFrameFamily.ae_adelicFrameOrbit` combines this conclusion
with `ae_realFrameOrbit` using the two projections of the product measure.
The pair of isometries gives a preimage under `unitaryFrameProjection`, the specialization of
`frameOrbitProjection` to
`adelicUnitaryAction`. This proves the conullness clause of
`HasFrameOrbitRectangle`. The stabilizer measures and rectangle volume
identity are separate hypotheses in that definition.
