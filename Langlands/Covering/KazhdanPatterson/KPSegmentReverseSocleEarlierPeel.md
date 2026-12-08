# Peeling the earlier segment in the reverse-product socle

Module `Langlands.Covering.KazhdanPatterson.KPSegmentReverseSocleEarlierPeel`.

`KPSegmentEarlierPeelCondition` assumes commutation of the first-member
representation of the earlier segment with the later segment
representation. It also assumes that the initial weak class of the
remaining part of the earlier segment is absent from the later segment.

`KPProductCalculus.socle_isSubrepresentationOf_pair_of_commuting_rightSplit`
uses the irreducible product of two commuting factors to exchange their
positions in a three-block product by induction in stages. This embeds
the original two-block product into the reordered triple, where the
Jacquet multiplicity condition controls its socle. The left-split
embedding then puts that socle into a two-block product at the original
outer character.

For \(A\) preceding \(B\), the first weak class of \(A\) is absent
from \(B\). Under `KPSegmentEarlierPeelCondition`, the first weak class
of the tail of \(A\) is also absent. The three-block multiplicity
criterion applies with the first-member representation of \(A\),
\(Z(B)\), and \(Z(A.\mathrm{terminal}\ 1)\) in this order.
`KPProductCalculus.socle_isSubrepresentationOf_pair_of_peel_earlier`
gives the resulting embedding of the socle of \(Z(B)\times Z(A)\)
into a product of the first-member representation of \(A\) and an
irreducible subrepresentation of \(Z(B)\times Z(A.\mathrm{terminal}\ 1)\).

This is the embedding in Lapid and Mínguez, Appendix A, Lemma A.9,
equation (A.5). The covered proof uses induction in stages and Jacquet
multiplicity from Kaplan, Lapid and Zou, Proposition 5.2(4) and §5.5.
[Kaplan, Lapid and Zou](https://doi.org/10.1090/ert/659)
