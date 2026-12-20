# The exponential product on ultrametric balls

`Langlands.Endoscopy.Tempered.ExponentialProductStatement` supplies the
analytic product estimate used in `BracketProductStatement`. This is a
derived estimate for the regular coefficient argument of AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
Appendix D.4, pp. 188–189. It makes the orders of the exponential errors
explicit in the compact subgroup construction motivated by S. Varma,
*On a result of Moeglin and Waldspurger in residual characteristic 2*,
Lemmas 5 and 6, PDF pp. 8–10.

Let \(F\) be a nontrivially normed ultrametric field of characteristic
zero and \(A\) an ultrametric Banach algebra over \(F\). Suppose \(Y\)
embeds additively and topologically in \(A\) by \(i\), and \(G\) is a
topological group with an injective monoid homomorphism \(\rho:G\to A\).
Assume a local homeomorphism \(e\) from a neighborhood of zero in \(Y\)
onto an open subset of \(G\) satisfies \(\rho(e(x))=\exp(i(x))\)
throughout its domain. Assume a biadditive map \(c\) on \(Y\) realizes
\[
 i(c(x,y))=\tfrac12(i(x)i(y)-i(y)i(x)).
\]

Write \(B(r)\) for `chartBall i r`, the inverse image of the closed ball
of radius \(\max(r,0)\) centered at zero. There is a real \(D\ge1\)
such that, for every sufficiently small positive \(r\), `QuadraticChart`
holds with
\[
 M=B(r),\qquad S=B(Dr^2),\qquad J=B(D^2r^3).
\]
In particular the product has coordinates in \(M\) with the asserted
cubic error, without any lower bound on the residue characteristic.
Existence of the exponential chart for \(G\) is a hypothesis here.
