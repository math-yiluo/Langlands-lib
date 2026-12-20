# Descent along maps of unramified points

`CompletedPointDescentStatement` supplies the compatibility between a
stabilizer and its ambient group needed for Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Proposition 8.2.5 and Lemma 8.2.6, pp. 144–145.
It is a functorial consequence of the periodic point comparison in
`CompletedPoints`. It applies to any homomorphism of affine group schemes
of finite type over a nonarchimedean local field \(F\).

Let \(K\) be a separable closure, \(I\) the inertia subgroup and \(L\)
the completion of \(K^I\). For each such group \(G\), the map
\[
  j_G:G(K)^I\longrightarrow G(L)
\]
is uniquely specified by `IsCompletedPointMap`, which requires the same
point over \(K^I\) to produce both entries. The map is injective.
For each lift of geometric Frobenius it respects the actions and its image
consists exactly of the points of positive period. It induces an
isomorphism of the full Galois invariants with the Frobenius fixed
subgroup over \(L\), compatible with extension of \(F\)-points.
Here \(G(L)\) is the group of rational points of the base change.

`CompletedPointSquare` records two consequences for \(f:G\to H\).
The maps \(j_G,j_H\) commute with \(f\) on inertia invariants. If
\(f_L\) is injective on points, then for every \(b\in H(K)^I\) and
\(z\in G(L)\) with \(j_H(b)=f_L(z)\), there exists \(a\in G(K)^I\)
such that \(f_K(a)=b\) and \(j_G(a)=z\). In particular a transporter
whose completed Frobenius difference lies in an embedded stabilizer
can be tested in that stabilizer on the algebraic side.
