# Descent from the segment diagram

`normalizedHolomorphicAt_of_centeredSegmentDiagram` gives the centered
Speh-block conclusion of Mœglin and Waldspurger, §I.10. Its hypotheses are
`LanglandsQuotientImageStatement`, the square-integrable segment diagram
`SquareIntegrableSegmentDiagramStatement` (the diagram of §I.8 and §I.11),
and the reversal-image hypothesis `hRange` identifying the image of each
value of the within-segment reversal \(H_2\) with the range of the induced
refinement. `LanglandsQuotientImageStatement` is used twice: through
`centeredSegmentDatum_exists_normalizedImage` it supplies the local
normalized images that the diagram requires, and through
`normalizedHolomorphicAt_of_centeredSegmentIntegralSquare` it supplies the
coarse normalization comparison. The ordering by real part places the
reordered fine factors in the diagram's first region, and a permutation of
whole segments preserves their internal order.

The diagram gives a regular nonzero value of the normalized restriction.
The equality of the source images at the specified parameter lets
`RationalFamily.exists_restriction_changeOfEmbedding` express this restriction in
the refinement realization while retaining its denominator and nonzero
value. `orderedRefinementInducedIntegralSquare` then supplies the comparison
of unnormalized integrals used to descend to the coarse operator.

`normalizedHolomorphicAt_of_centeredSegmentReversalImage` constructs the
refinement family from the centered local inclusions by determinant shifts.
A map with their centered evaluation formula agrees with the refinement at
the specified parameter. Its reversal range then supplies the image equality
used in the descent.
