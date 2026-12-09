# Removing an end member from a product of segment cosocles

The ascending and descending words of a one-member segment coincide.
`IsKPSegmentReversedSocle.isKPSegmentSocle_of_length_eq_one` transfers the
socle across this identity. Commutation of two cosocles is symmetric by
existence of a product in the swapped order and uniqueness of the ordered
product at the same outer character.

`KPHeadPeelingFor` is the initial-singleton step for segment cosocles in
the Hilbert-symbol Kazhdan–Patterson family. Suppose a segment of length
at least two splits into its first member and its terminal subsegment.
If another segment misses the weak class of that first member and its
cosocle commutes with both pieces, the two full cosocles commute.

The proof uses the descending product for the embedding of the first
cosocle and the ascending product for its quotient. Every weak support
of the irreducible product of the two remaining cosocles is their support
sum. `KPProductCalculus.headPair_supportInMembers` places its classes in
the two segment supports, and these supports omit the peeled class.
The Jacquet support criterion gives
multiplicity one when the peeled member is placed last. The exchange
argument identifies both orders of the original product.

`KPHeadTerminalPeelingFor` is the corresponding step at the other end.
It uses the same descending embedding and ascending quotient. The
terminal member appears first in the embedding, and the multiplicity-one
test places that member first in the reassociated pair.

This step adapts the singleton removal in Lapid–Mínguez, Lemma A.7, to
the cosocle induction order in Kaplan–Lapid–Zou, Propositions 7.2 and 7.4.
[Lapid and Mínguez](https://arxiv.org/abs/1411.6310), [Kaplan, Lapid, and Zou](https://doi.org/10.1090/ert/659)
