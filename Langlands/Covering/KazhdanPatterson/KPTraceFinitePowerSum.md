# The finite comparison on the corrected spectral fibre

`EllipticFamily` groups the local comparison pairs with elliptic support at
each selected finite place. For an ordinary distribution `A` on the finite
tests and an indexed family of covering subspaces, `FinitePowerSum` asks for
one nonzero scalar and natural multiplicities such that the weighted sum of
the isotypic character products converges to `A` on all these families.
This formulation isolates the elliptically supported sum used by
`comparison_of_isotypic`.

`MatchedPowers.finiteSum` derives the sum on the central Satake fibre of
`CorrectedPlaces.fiber` from the matched powers, the spherical orbital
transfer hypothesis and the data for tensor comparison. It assumes the
outside fixed vectors, selected scales, corrected units, cutoffs, measure
normalizations, uniformizers and orthogonal decomposition required by
`RealizesTensor.isolateCorrected`, together with the two weight formulas
with nonzero scales. The ordinary distribution enters through
`KPTraceLinearWeight`.

For each elliptic family and odd index, `MatchedPowers.fill` completes the
tensor while retaining the infinite tests. `RealizesTensor.assembleCorrected`
supplies regularity and matching, so `RealizesTensor.isolateCorrected` gives
the compression sum. The tensor factors and the realization hypothesis
provide continuity and compact support of the ordinary adelic test. The
ordinary weight formula rewrites the value of the sum, and
`CorrectedPlaces.WeightFormula` evaluates each term using its central action
and any corresponding infinite block value. This proves `PowerCompressions`
with the same fibre and the same scales for every test. Finally
`PowerCompressions.extract` removes the infinite factors and supplies the
common multiplicities and scalar. No existence of matched powers or
spherical orbital transfer is asserted here.
