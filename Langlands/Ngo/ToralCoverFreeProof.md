# Freeness over the Weyl invariants

The reduction `toralCoverFree_of` uses invertibility of the Weyl group order,
primality of the linear roots, and the assertion that the differences for each
nonidentity element generate an ideal containing a root. Only nonvanishing of
the linear roots is needed here. No spanning condition on the roots is used.

The action on the symmetric algebra fixes the scalars in the invariant ring.
Its integrality for a finite group, together with finite generation in polynomial
coordinates, implies module finiteness. A reflection acts as the identity after
passing to the quotient by its root, as can be checked on each lattice element
using the reflection formula. Thus each difference is divisible by this root.
In polynomial coordinates, a nonzero quotient has strictly smaller total degree
since the root has degree one and the action preserves the degree filtration.
Reflections generate the group, so `dividedDifferenceFlat` applies. The invariant
subalgebra is graded by `toralInvariants_component`, and `gradedFiniteFlatFree`
now gives a finite basis.

An element acting trivially has zero difference ideal and hence must be the
identity. This faithfulness lets `IsGaloisGroup.card_eq_finrank'` identify the
size of the basis with the group order. The proof includes the case of a trivial
group.

`toralCoverFree` applies this argument with `weylOrderUnit`, `toralRootPrime`
and `toralWeylFree` under `GoodCharacteristic k b`. The basis is indexed by
`Fin (Nat.card P.weylGroup)`. When the root set is empty the order is one,
including when the character lattice has rank zero.
