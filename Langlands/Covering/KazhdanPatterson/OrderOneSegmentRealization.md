# Realizing ordinary segments on the one-fold cover

`OrderOneSegmentRealization` records a cuspidal segment on a one-fold cover
with start zero and with `orderOneCuspidalLinear` equal to a specified ordinary
segment. This internal construction allows statements about products of covered
segment heads to be applied to arbitrary ordinary segments. It supplies the
reverse direction of the construction of ordinary segments in
`OrderOneSegmentPrecedence` at the level of existence.

## Pullback of a supercuspidal representation

`orderOneFromLinear_supercuspidal` shows that pulling a supercuspidal object
back through the degree-one projection gives an irreducible quasicuspidal
object. The round-trip isomorphism gives irreducibility after transport to
the linear group, and `orderOneToLinear_isIrreducible_iff` reflects it.
The transported object is supercuspidal by the same isomorphism. Its Jacquet
modules vanish along proper standard parabolics. The comparison isomorphism
in `orderOneParabolicFunctors` therefore gives vanishing of the covered
normalized Jacquet modules. Identifying coinvariants for the trivial character
with ordinary coinvariants proves the required quasicuspidality.

## Existence for Hilbert covers

`OrderOneSegmentRealization.nonempty` applies to the Steinberg family with
Hilbert pairing or its inverse, the specified determinant twist and splittings,
and covering degree one. Choose a representative of the supercuspidal class at
the base of the given segment. For its pullback, `kpTwoCuspidalProduct` gives a
reducibility exponent. Use that exponent, start zero and the original length.
Transport of the base returns the same supercuspidal class by the round-trip
isomorphism. The zero real twist fixes that class, giving equality of segments.
