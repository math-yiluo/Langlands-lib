# Growth of the compressed trace

Fix a level \(d\ge3\) and the finite-rank projection \(P\) onto vectors
fixed by the base principal subgroup. Define `size P T` to be the sum of
absolute values of the matrix entries of \(PT\) on the range of \(P\) in
a fixed basis. This controls the absolute trace and is submultiplicative
for products with \(P\) inserted between factors.

For \(T=\rho(gh)\), insertion between \(\rho(g)\) and \(\rho(h)\) is
justified when the subgroup at \(g\) lies in the product of those at the
identity and \(gh\). This holds for integral outer factors and for the
diagonal steps used in `mag_torus` by [Congruence](Congruence.md).
Removing the positive and negative steps of a vector with entries bounded
by \(m\) leaves a vector bounded by \(m-1\) when \(m>0\). Compactness
and smoothness bound the integral factors and the finite set of single
steps by a common \(B\ge1\). Induction followed by Cartan decomposition
bounds the compressed size by \(B^{2m+3}\).

Conjugating a block \(Q_x\) by the inverse of its representative \(X\)
transports its defining list to distinct neighbours of the base vertex.
There are only finitely many such lists, regardless of how the well-order
breaks ties. These centered projections therefore have uniformly bounded
size. The intertwiner \(A\) preserves the base fixed space, and conjugation
transforms \(\rho(g)A\) to \(\rho(X^{-1}g\theta(X))A\). Factoring the
finite-rank trace through the base space proves `block_growth`,
\[
 |\operatorname{tr}(Q_x\rho(g)A)|\le C B^{2m+3}
 \quad\text{if }X^{-1}g\theta(X)\text{ is bounded by }m.
\]
All norms here concern scalars or finite matrices.

## Origin

This is an internal step of the [local trace proof](../HarrisClozelLocalTraceProof.md).
The application is the regular-set nonvanishing used in L. Clozel, *Représentations
galoisiennes associées aux représentations automorphes autoduales de GL(n)*,
Publ. Math. IHÉS 73 (1991), proof of Proposition 4.11, printed pp. 129–130
after (4.21). The auxiliary argument here is derived directly for that application.
