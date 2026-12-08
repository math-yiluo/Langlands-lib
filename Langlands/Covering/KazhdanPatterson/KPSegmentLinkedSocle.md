# Irreducible socles for adjacent pieces of genuine cuspidal segments

Module `Langlands.Covering.KazhdanPatterson.KPSegmentLinkedSocle`.

These are supporting results for the empty-intersection socle formula of
Kaplan, Lapid, and Zou, Proposition 7.4 (p. 1083). The proof uses their
coordinate geometric lemma and Jacquet multiplicity and socle criterion
from §5.5 (Proposition 5.7 and Lemma 5.8, pp. 1070–1071), and the segment
construction of §7.1. [Kaplan, Lapid, and Zou](https://doi.org/10.1090/ert/659)

`KPCuspidalSegment.WeakSupportsDisjoint` expresses that the weak classes of
members of the two cuspidal segments are disjoint. Every weak cuspidal support
of a segment socle consists of the weak classes of its members.
Consequently `kpWeakCuspidalSupportsDisjoint_segmentPair` gives disjoint weak
cuspidal supports for any pair of segment socles of segments satisfying this
condition.

`KPProductCalculus.isIrreducibleSocle_segmentPair_of_ne` applies the diagonal
support criterion to the two irreducible inducing factors. This gives
multiplicity one for their tensor product in the Jacquet module of the induced
representation. The Jacquet socle criterion supplies an irreducible
subrepresentation of multiplicity one and identifies every irreducible
subrepresentation up to isomorphism. The multiplicity-one socle lemma then
identifies their images. The theorem transports the resulting socle relation to
the supplied irreducible subrepresentation of the product.
`KPProductCalculus.isIrreducibleSocle_segmentPair_of_ne_of_sub` uses the
isomorphism of products of the same two factors at the same inducing central
character to transport the subrepresentation from one such product to another.

On one cuspidal line, equality of member weak classes forces equality of the
integer coordinates. The initial and terminal segments of a proper split
occupy disjoint intervals, so their member weak classes are distinct.
`KPProductCalculus.isIrreducibleSocle_initialSplit` uses the initial split
embedding of `Z(U)` into the product of those two pieces and the socle criterion
just described. `KPProductCalculus.isIrreducibleSocle_of_weaklyEquivalent_split`
transfers this result to segments weakly equivalent to the two pieces and to
the whole segment. It uses `IsWeaklyEquivalent.constituents` to transport the
segment-socle hypotheses, and the degree equalities from weak equivalence to
transport the product and its final socle relation. The transfer uses the
uniqueness of the reducibility exponent.
