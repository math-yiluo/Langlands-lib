# Irreducible products of singleton segments in a common weak class

`KPSegmentRepresentationChoice.HasSingletonMemberClass` asserts that
the chosen representation of each singleton cuspidal segment is
irreducible and has the weak class of its sole member. For socles,
the one-block product comparison gives this class after transport
from the cuspidal rank to the segment degree. For cosocles, the
induction of a singleton segment is irreducible because the inducing
Levi is the whole group. Its irreducible head is equivalent to the
induction and is also its socle, so the same comparison applies.

`HasKPCommonEndLadderTerminalProducts.hasIrreducibleSingletonClassProducts`
applies this property to an ordering of singleton segments in a
common weak class. For an ordering of length at least two, its first
segment supplies a cuspidal line and a terminal coordinate for the
common-end ladder. The common weak class determines the rank of each
factor. The ladder gives an irreducible product of that class with
as many factors as there are segments. The comparison in
`HasKPIrreducibleInducedProductOfWeakClass.isIrreducible` then gives
irreducibility of the supplied product at its realized central
character. The empty and one-factor cases use
`KPMultisegmentOrdering.IsProductOf.isIrreducible_of_length_le_one`.

For the Hilbert-pairing family, `kpSingletonClassProductIrreducibility_of_twoSegment`
derives the ladder hypothesis from `KPTwoSegmentProductStatement` and
applies the comparison to both socles and cosocles.
`kpUnlinkedProductIrreducibility_of_twoSegment` combines this case
with `kpUnlinkedProductIrreducibility_of_twoSegment_and_singletonClass`.
It yields the all-length weakly unlinked product statement under the
two-segment hypothesis. This is a reduction for the irreducibility
input used in Kaplan, Lapid and Zou's proof of Theorem 7.5, p. 1084.
