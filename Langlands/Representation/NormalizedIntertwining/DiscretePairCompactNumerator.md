# A compact numerator for the two-block standard intertwining operator

Let the inducing representations of a two-block p-adic general linear group
be irreducible quotients of the increasing normalized inductions of their
segments, using actual supercuspidal representatives of the segment
beginnings. The segment degrees match the block sizes and the two segments
have the same cuspidal rank. Use the inversion quotient measure associated
with an additive Haar measure on the field and compatible regular two-sided
Haar measures on the target radical and the intersection of radicals.

`DiscretePairCompactNumeratorStatement` asserts that on any set of
unramified Levi characters where the standard integral has full domain,
the standard compact operator multiplied by `discretePairCompactDenominator`
is polynomial. This scalar is the evaluation of
`segmentPairUniversalSupportPolynomial` at `segmentOpenUniformizerRegular`
for the second inducing block.

The proof transports the first scalar block of the reversed Levi to the
common Levi. It acts through the uniformizer on the second inducing block
and through the identity on the first. The central scalar formula for the
segment quotient and multiplication of scalars on the tensor product give
the open-cell action. The determinant-parameter specialization identifies
this action with evaluation of the regular scalar at every Levi character.

`discretePairOpenCellChart` supplies the chart from the intersection quotient
to the open orbit. The inversion measure is finite on compact sets by its
description as the image of a finite product of Haar measures under
homeomorphisms. Iwasawa decomposition gives compact representatives for the
source parabolic quotient. With these facts and
`discretePairUniversalJacquetSupport`, `openCellStandardNumerator` gives the
polynomial operator with the specified scalar.

This is the compact operator step in a support-filtration approach to the
simple-pole assertion of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*,
§I.4(i), printed pages 611–612.
