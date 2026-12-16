# The arithmetic twist as an isomorphism of prime-local PEL tuples

For `x` of type `MarkedTuple`, `MarkedTuple.twistIso` upgrades its arithmetic twist
\(j\colon B^{(p^r)}\to B\) to a prime-to-\(p\) isomorphism from the pullback tuple to
the original tuple. Its polarization scalar is the prime-local unit of the marked
virtual datum. This is an internal consequence of the marked tuple data, needed
to attach an away level to the tuple.

Write \(F\) for relative Frobenius. The rational composite \(j\circ F\) is the
conjugate of the prescribed virtual Frobenius by the marking (`frobenius_eq`).
It commutes with the rational action by conjugation. Naturality of \(F\)
therefore gives the intertwining equation for \(j\) after precomposition with
\(F\). Cancel the rational isomorphism induced by \(F\) and use injectivity of
rationalization on prime-local morphisms.

The polarization identity of the virtual datum transports by the marking.
Its rational rescaling factor is nonzero and cancels. Thus the composite
pulls back the marked polarization to its multiple by \(p^r\) times the
prescribed unit. To separate the two factors, clear a prime-to-\(p\)
denominator of the tuple polarization and apply the relative Frobenius
pullback formula to the resulting genuine polarization, as in
`HarrisKottwitzTraitVirtualPolarization`. After returning to rational
morphisms, injectivity of pullback by \(F\) gives the scalar of \(j\).
Injectivity of rationalization gives the equation on prime-local morphisms.
