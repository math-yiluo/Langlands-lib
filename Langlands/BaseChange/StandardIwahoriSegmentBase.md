# Supercuspidal bases of segment quotients with standard Iwahori fixed vectors

`StandardIwahoriSegmentBaseStatement` applies to an irreducible quotient of
the normalized induction of a segment over a \(p\)-adic field. If the
quotient has a nonzero standard Iwahori fixed space, then a supercuspidal
representative of the base has rank one and has a nonzero fixed space under
its own standard Iwahori.

Compact averaging lifts a nonzero fixed vector through the quotient map to
the segment induction. The `PadicField` and `LocalFieldData` normalized product
inductions are equivalent, so `standardIwahoriInducedBlocks` applies to the
lift. Its zeroth inducing factor is the base itself, because the twist with
exponent zero is trivial. The vanishing
`standardIwahoriSupercuspidalVanishing` excludes every rank greater than one.
