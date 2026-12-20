# Commutator directions in an exponential chart

`Langlands.Endoscopy.Tempered.ExponentialDirectionStatement` gives the
first-order input for `TangentAverageStatement` in the local character
expansion argument motivated by AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, Appendix D.4, pp. 188–189.
It is a consequence of differentiation at zero of the exponential series.

Let \(F\) be a nontrivially normed ultrametric field of characteristic
zero and \(A\) a complete normed \(F\)-algebra. A topological group \(G\)
acts on an \(F\)-vector space \(Y\) endowed with a topology making scalar
multiplication continuous. Assume that a linear topological embedding
\(i:Y\to A\) and a continuous monoid homomorphism \(\rho:G\to A\) satisfy
\[
i(gw)=\rho(g)i(w)\rho(g^{-1}).
\]
Let \(e\) be an open partial homeomorphism from \(Y\) to \(G\) with
\(0\) in its source, \(e(0)=1\), and \(\rho(e(x))=\exp(i(x))\) on its
source.

Fix \(p\in F^\times\) with \(p^h\to0\). If \(X,z,u\in Y\) satisfy
\(i(u)=i(X)i(z)-i(z)i(X)\), then `OrbitDirection G p z u` holds.
Thus the scaled displacements converge to \(u\) as the index tends to
infinity and the base point independently tends to \(z\).
