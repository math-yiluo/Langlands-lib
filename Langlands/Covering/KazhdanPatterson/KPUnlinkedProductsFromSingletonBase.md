# Unlinked products from the singleton base

`KPUnlinkedHeadPairIrreducibilityStatement` is the cosocle part of the unlinked irreducibility
assertion in Proposition 7.4 of Kaplan, Lapid and Zou. It quantifies over the parameter-\(c\)
Kazhdan–Patterson family formed using the Hilbert pairing or its inverse. For each faithful
coefficient character and each pair of weakly unlinked cuspidal segments, it asks for
irreducibility of every realized normalized product of their cosocles at the specified
central character. [Kaplan–Lapid–Zou, Proposition 7.4](https://doi.org/10.1090/ert/659)

`hasIrreducibleUnlinkedPairs_socle_of_singletonBase` derives irreducibility of the corresponding
socle pairs from `KPSegmentSingletonBaseStatement`. It uses
`kpSegmentsCommute_of_not_isWeaklyLinked_of_singletonBase` for segments of equal cuspidal rank
and `kpSegmentsCommute_of_rank_ne` for segments of different cuspidal ranks. From the given
metaplectic tensor and its induced product, `KPProductCalculus.exists_pair_swap` supplies
a product in the reverse order at the same central character. The commutation theorem then
gives irreducibility of the original product.

`hasIrreducibleUnlinkedProductsAt_socle_of_singletonBase` uses the socle pair result at any
ambient rank. The common-end ladder construction gives irreducibility of realized products
of singletons in one weak class. The endpoint reduction then uses the first endpoint for
socles, together with the weak cuspidal support of each segment socle.

`kpUnlinkedProductIrreducibility_of_singletonBase_and_headPairs` assumes both
`KPSegmentSingletonBaseStatement` and `KPUnlinkedHeadPairIrreducibilityStatement`. In the cosocle
case, the socle pair result still supplies the common-end ladder construction. The endpoint
reduction uses the assumed cosocle pair result, the last endpoint, and the weak cuspidal
support of each segment cosocle. These two applications give
`KPUnlinkedProductIrreducibilityStatement`, the irreducibility assertion used in the proof of
Theorem 7.5. [Kaplan–Lapid–Zou, proof of Theorem 7.5](https://doi.org/10.1090/ert/659)
