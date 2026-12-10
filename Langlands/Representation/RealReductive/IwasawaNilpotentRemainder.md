# Contraction of an Iwasawa nilpotent factor

Write the Iwasawa coordinates of \(g\) as
\(g=\exp(A(g))\exp(N(g))k(g)\). For \(X\) in the split Lie algebra, let
\(a=\exp(A(g)-X)\).
`IwasawaCoordinates.iwasawaNilpotentRemainder X g` is
\(a\exp(N(g))a^{-1}\). Since the split Lie algebra is abelian, moving
the nilpotent exponential to the left gives
\[
\exp(-X)g=\bigl(a\exp(N(g))a^{-1}\bigr)a k(g).
\]

Suppose the nilpotent Lie algebra has a finite basis of simultaneous
eigenvectors for the adjoint actions of the split Lie algebra, with
eigenvalues \(\alpha_i\). If all \(\alpha_i(X)\) tend to \(+\infty\)
along a filter, the nilpotent remainder tends to the identity uniformly
for \(g\) in any compact subset of the group.

The proof exponentiates the adjoint eigenvector identity and uses
equivariance of the exponential under conjugation. In the basis, the
logarithm supplied by this conjugation has coordinates
\[
e^{-\alpha_i(X)} e^{\alpha_i(A(g))} N_i(g),
\]
where \(N_i(g)\) are the coordinates of \(N(g)\). The second and third
factors vary continuously in \(g\). Treating the first factors as
independent parameters gives a continuous finite sum that vanishes
when all those parameters are zero. Continuity of the exponential and
compactness give a single parameter neighborhood for any specified
identity neighborhood, and the first factors eventually lie in it.
