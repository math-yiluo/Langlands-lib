# An invariant neighborhood in the twisted semisimple slice

Let \(R\) be a finite-dimensional complete normed algebra over a complete
nontrivially normed field \(F\), and let \(\alpha\) be an \(F\)-algebra
automorphism of \(R\) that is semisimple as a linear map. Write \(S=R^\alpha\)
for its fixed algebra.

`exists_twistedSliceNeighborhood` gives an open neighborhood \(V\) of zero
in \(S\), invariant under \(S^\times\)-conjugation and contained in
`adjointConjugationDomain α`. For \(x,y\in V\), every \(r\in R\) satisfying
\(r(1+x)=(1+y)\alpha(r)\) lies in \(S\).

`twistedSliceFromIdentityNeighborhood` translates a subset of \(S\) by
\(-1\), intersects it with the conjugation domain, and takes its saturation
under fixed units. Apply it to the neighborhood from
`exists_sliceIntertwinerNeighborhood`. Each conjugation is a homeomorphism, and the conjugation
domain is invariant by `adjointConjugationDomain_conjugation`. If \(x,y\)
are conjugates of \(x_0,y_0\) in the original neighborhood by \(u,v\)
respectively, then \(v^{-1}ru\) intertwines \(1+x_0\) and \(1+y_0\).
The local intertwiner assertion fixes this element under \(\alpha\). Since
\(u,v\) are fixed, it also fixes \(r\).

This is the invariant form of the local slice and transporter construction
used in descent near a semisimple element. The two inputs are the
fixed-algebra transporter lemma and the submersion domain for
`adjointConjugationMap`.
