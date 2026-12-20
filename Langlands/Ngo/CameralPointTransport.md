# Transport of cameral points

The character lattice used to describe the split centralizer may be identified
with that of the toral twist by an arbitrary isomorphism of root data.
`OverEquiv e f` records that the test ring isomorphism `f` respects the
induced identification of the two invariant algebras. This is an internal
change of coordinates for `Cameral.fixedPoints` and `Cameral.rootPoints`.

`OverEquiv.cover` applies the toral algebra isomorphism on the first tensor
factor and `f` on the second. Induction on tensors proves the inverse
identities and commutation with the Weyl group via `toralWeylEquiv`.
Transporting the values by this ring map and the characters by the inverse
lattice map gives `OverEquiv.pointsEquiv`. The conjugation identifying the
Weyl groups sends each generating reflection to the reflection indexed by
the corresponding root. Thus precomposing a reflection-fixed geometric
point with the cover map preserves its fixedness. The value of the
corresponding root agrees there, giving `OverEquiv.mem_iff` by transport
in both directions.
