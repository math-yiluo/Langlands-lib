# Trivial fppf torsors

A section identifies a left torsor with the regular left torsor.
This is the trivialization used for the description by loops in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.1, p. 39. The construction
works over an arbitrary base scheme.

For a flat, locally finitely presented group scheme \(G\) over \(S\),
`FppfTorsor.trivial G` has underlying scheme \(G\) and the left multiplication
action. The unit section gives surjectivity. For any two points \(x,y\) on
the same test scheme the unique solution to \(gx=y\) is \(yx^{-1}\).
The pointwise criterion for the shear map gives its invertibility.

For a section \(s\) of an fppf \(G\)-torsor \(P\), `orbitMap` sends \(g\)
to \(g\cdot s\), with \(s\) pulled back to the test scheme. Simple
transitivity makes this map bijective on all points, so Yoneda gives an
isomorphism. Associativity proves equivariance, yielding `ofSection`.
Conversely `sectionOfHom` evaluates an equivariant isomorphism from
the regular torsor at the identity. Equivariance recovers its value at
every point from this section (`comp_hom`), and the unit acts trivially.
These are the two inverse laws of `trivializationEquiv`.
