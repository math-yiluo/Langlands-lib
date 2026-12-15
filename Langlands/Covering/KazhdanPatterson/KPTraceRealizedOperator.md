# The covering operator for a realized adelic tensor

`KPTraceCoverData.CoverRegularity` collects the local hypotheses for
`kpTraceTensorFactors.exists_operator` in the coordinates used for matching.
The covering factors are locally constant at all finite places and satisfy
`kpTraceArchConvolution` at infinity. At some finite place the factor is the
pullback of a supercuspidal function on the twisted cover with a local split
topology and its Borel measurable space.

`RealizesTensor.exists_coverOperator` assumes these hypotheses on a tensor
with the factorization data `RealizesTensor`, a pair of central cutoffs,
and a nonzero finite invariant measure on the automorphic quotient. It uses
Haar measures on the local covers, the positive real split factor, the
centre of the split quotient and the split quotient itself, with right
invariance on the split factor and split quotient.

The realization gives continuity and compact support of the split average.
`RealizesTensor.rational` supplies the character for
`kpTraceRationalCharacter.test` with the given covering cutoff. By
`kpTraceCoverSplit_apply` the second coordinate is the quotient map, so this
character pulls back to the given adelic central character. Its restriction
to the coefficient group follows from compatibility. The local change of
coordinates is a homeomorphism preserving projection, which permits the
application of `kpTraceTensorFactors.exists_operator`.

The resulting trace-class operator integrates the cutoff central average.
It has discrete, genuine image of the specified central character and
inherits left symmetries of the split average. Its trace satisfies the
covering trace hypothesis of `RealizesTensor.compare`.
