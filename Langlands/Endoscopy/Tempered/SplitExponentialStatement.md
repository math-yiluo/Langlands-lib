# Exponential charts for the split symplectic and odd orthogonal groups

`Langlands.Endoscopy.SplitBC.SplitExponentialStatement` gives the local
matrix product estimate for the models in `Endoscopy.Classical.SplitBC`
over any nonarchimedean local field \(F\) of characteristic zero. It is a
derived ingredient of the regular coefficient argument of AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
Appendix D.4, pp. 188–189, in the matrix conventions of §§1.2 and A.3.
The orders of the errors serve the construction of compact Whittaker
subgroups as in S. Varma, *On a result of Moeglin and Waldspurger in
residual characteristic 2*, Lemmas 5 and 6, PDF pp. 8–10.

For \(G=\mathrm{Sp}_{2n}\) or split \(\mathrm{SO}_{2n+1}\), write \(Q\)
for `gram` and \(\mathfrak g\) for the matrices satisfying
\(X^tQ+QX=0\). Let \(B(r)\) be `lieBall`, defined using the maximum of
the entry norms for the local field norm, with negative radii truncated
at zero.

There is a local homeomorphism from a neighborhood of zero in
\(\mathfrak g\) to a neighborhood of the identity in \(G(F)\), given
throughout its domain by the matrix exponential. With the biadditive
half-commutator \(c(X,Y)=(XY-YX)/2\), some \(D\ge1\) gives
`QuadraticChart` on \(B(r), B(Dr^2), B(D^2r^3)\) for every sufficiently
small positive \(r\). In particular products on the first ball have
logarithms on that ball equal to \(X+Y+c(X,Y)\) modulo the third.
The assertion concerns the chart and its product law. It does not assert
a Haar normalization or a Whittaker factorization.
