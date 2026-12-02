# Grouping the terms of a two-place character identity

The two-place character sum in Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples p-adiques*, §B.1.b and §B.1.f,
has finite support and positive integral multiplicities. When the terms are
indexed by the summands of an automorphic spectrum, different summands may
have equivalent first-place factors.

The theorem `hasTwoPlaceCharacterIdentity_of_finite_family` partitions the
finite index set into equivalence classes of the first factor. It then
partitions each fiber into equivalence classes of the second factor and adds
the original multiplicities in the fiber. Character values agree under
representation equivalence, so reindexing the two finite sums gives
`HasTwoPlaceCharacterIdentity`. Each resulting multiplicity is positive
because the fiber contains a representative. The classes of the distinguished
index preserve the equivalences to the prescribed first factor and the
trivial auxiliary factor.
