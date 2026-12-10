# Irreducibility of products of weakly unlinked Kazhdan–Patterson segments

`kpUnlinkedProductIrreducibility` proves
`KPUnlinkedProductIrreducibilityStatement` for the parameter-`c`
Kazhdan–Patterson family. For pairwise weakly unlinked cuspidal segments it
proves irreducibility of each realized normalized product of their segment
socles and of each realized normalized product of their segment cosocles.

The proof uses `kpSegmentSingletonBase` for the socle singleton cases. For
cosocles, the two length-two endpoint cases follow from
`isIrreducible_initialSingletonHeadPair` and its smooth-dual transfer
`hasKPTerminalSingletonHeadProducts_of_initial`. The singleton at the middle
of a length-three interval shares its midpoint and has an earlier final
coordinate, so `isIrreducible_centeredSegmentHeadPair` applies. Each of these
three computations starts with the singleton as the first factor.
Commutation of an irreducible product identifies it with the reverse
product at the same outer central character. `kpHeadSingletonBase` gives
these three commutation cases in the form `KPHeadSingletonBaseFor`.

`kpNearNestedHeadCommuteFor_of_singletonBase` uses these cases and the common
Jacquet cut. `kpSegmentHeadsCommute_of_not_isWeaklyLinked_of_near` also uses
endpoint removal and the separated and different-rank cases. The resulting
cosocle pair irreducibility and the socle singleton base give the result for
arbitrary length through
`kpUnlinkedProductIrreducibility_of_singletonBase_and_headPairs`.

The target is the irreducibility assertion used in Kaplan, Lapid and Zou,
*Classification of irreducible representations of metaplectic covers of
the general linear group over a non-archimedean local field*, proof of
Theorem 7.5, p. 1084. That proof invokes Lapid and Mínguez,
*On parabolic induction on inner forms of the general linear group*,
Lemma A.7, manuscript pp. 49–50. The small cosocle cases use the centered
configuration from Lemma A.4, manuscript p. 47, and the Jacquet shortening
from Lemma A.6, manuscript pp. 48–49.
