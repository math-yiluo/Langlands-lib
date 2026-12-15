# From individual line realizations to the point theorem

`RealIndividualSegmentReductionStatement` is a conditional reduction of
`DiscreteSeriesSegmentDiagramAtPointStatement` to two hypotheses about single
centered real segments. They concern every irreducible admissible inducing
block of the indicated rank with a unitary discrete parameter and every
segment quotient in the sense of `IsSegmentQuotient`.

* `RealCharacterSegmentLine` asks that the segment for a real character be a
line on which the diagonal units act by the character exponent.
* `RealDiscreteSegmentLines` asks for `RealOriginalSegmentLine` for a rank-two
parameter and `RealRaisedSegmentLines` for every lower bound on the increase.
The first realizes the quotient by cohomological induction of the specified
line. The second supplies an irreducible admissible discrete series with
parameter increased by an integer at least the given bound, its centered
segment quotient, and the two inductions from a line and its extremal twist
in the same degree. The extremal twist gives the original quotient.

`realIndividualSegmentReduction` applies `realDiagonalShiftReduction`. The
positive discrete parameter to be increased comes from rank two by
`realDiscreteParameter_rank`. The proof chooses the length minus one of the
first segment as lower bound and replaces only the selected discrete series
and segment quotient. `realDiagonalRaisedPaired` gives the raised block
condition. The other block satisfies the fixed condition by
`realDiagonalFixedCharacter` or `realDiagonalFixedPaired`, according to its
rank. `realDiagonalSegmentImage` supplies the exterior shift and the required
diagonal image. The two line realization hypotheses remain assumptions here.
