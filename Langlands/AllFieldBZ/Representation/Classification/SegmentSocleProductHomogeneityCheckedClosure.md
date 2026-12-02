# Homogeneity of endpoint-separated segment-socle products

`Langlands.AllFieldBZ.Classification.segmentSocleProductHomogeneity` proves
`SegmentSocleProductHomogeneityStatement` for every nonarchimedean local field
package and its topological data. For an ordered product of actual segment
socles in positive degree, the endpoint hypothesis says that the beginning of
each later segment differs from the one-step determinant twist of the last
member of each earlier segment. Every nonzero invariant subspace of the
mirabolic restriction then has the same level as the restriction, for every
nontrivial unitary additive character. [Zelevinsky (1980), Theorem 6.2, p. 188](https://www.numdam.org/item/ASENS_1980_4_13_2_165_0/)

The proof applies `segmentSocleProductHomogeneity_of_derivatives` to
`segmentSocleDerivative` and `segmentSocleProductHighestDerivative`. The
single-segment formula comes from the Jacquet calculations and gives the
one-block case of the induction. In the induction step the two-orbit
restriction sequence has a homogeneous left mixed quotient. At the level of
the tail, the highest product derivative formula replaces each tail segment
by its initial truncation and drops the singletons. Cuspidal-product
embeddings and the mirabolic support shift turn an injection into both the
restriction and the quotient into a multiset inequality. Cancelling cuspidal
content forces a segment in the tail to start at the prohibited endpoint.
[Homogeneity assembly](SegmentSocleProductHomogeneityProof.md),
[Single-segment derivatives](SegmentSocleDerivativeProof.md),
[Highest product derivative](SegmentSocleProductHighestDerivativeProof.md)
