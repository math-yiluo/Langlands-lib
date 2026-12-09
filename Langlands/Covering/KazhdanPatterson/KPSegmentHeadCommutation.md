# Commutation of the cosocles of two segments

`KPSegmentHeadsCommute A B` means that each realization of the ordered
product of `L(A)` and `L(B)` is irreducible and realizes the reversed
product at the same outer central character. `KPNestedSegmentHeadsCommuteFor`
asks for this property with the inner segment first, whenever it is weakly
contained in the other segment and their base ranks agree.

The definitions package a property of the supplied cover data. In the
Hilbert-symbol Kazhdan–Patterson family of §4.1, weakly nested segments
fall under the irreducibility case of Proposition 7.4. Proposition 5.2(5)
identifies the two orders of an irreducible product at the same compatible
outer character.

At a character satisfying (4.7) in Remark 4.8, the ordered product is the
normalized induction of the tensor product (4.8), as defined in §5.2.
Given a realization of that ordered product, the Lean property requires
the same representation to realize both orders.
[Kaplan, Lapid, and Zou](https://doi.org/10.1090/ert/659)
