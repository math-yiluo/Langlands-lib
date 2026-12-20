# The top coefficient on an orbit

Work over an algebraically closed field \(K\) of positive characteristic
different from the prime \(\ell\). Write \(H^*\) for the total cup ring
`cupRing ℓ`, with scalars \(F=\overline{\mathbf Q}_\ell\) given by
`cupScalar`. For a line bundle \(L\) on \(X\) and a trivialization \(t\)
of the shifted Tate line, `cupChernPower ℓ X t L d` is the \(d\)-th power
of the degree-two class `cupChern ℓ X t L.schemePic` in this ring.

`OrbitCupStatement` considers a proper group scheme \(G\) acting on a
separated finite type scheme \(X\). The scheme-theoretic stabilizer of each
\(K\)-point of \(X\) is finite, expressed by finiteness of the base change
of `ActionStabilizer.stabProj` along the point. Let \(Z\) be a separated
finite type scheme with projections \(p,q\) exhibiting \(G\times_K X\).
Write \(a:Z\to X\) for the action evaluated on \(p,q\).

Fix \(d\ge 0\). The two cohomological hypotheses concern \(G\).

* For every ample line bundle \(M\) on \(G\), some trivialization on \(G\)
  gives a nonzero \(d\)-th power of its first Chern class.
* An \(F\)-algebra isomorphism \(e:\bigwedge H^1_c(G)\to H^*(G)\)
  carries generators to `compactIncl ℓ G.X 1`. Choose a basis of
  \(H^1_c(G)\) indexed by a finite linear order \(I\) of size \(2d\).

For the associated exterior basis \(b_T\), indexed by subsets \(T\) of
\(I\), the map
\[
 (f_T)_{T\subseteq I}\longmapsto
     \sum_T p^*e(b_T)\,q^*f_T
\]
from tuples of classes on \(X\) to \(H^*(Z)\) is bijective. If the sum is
\(a^*(c_1(L)^d)\) for an ample line bundle \(L\) on \(X\), using any
trivialization on \(X\), then \(f_I\) is a unit in \(H^*(X)\).

This is a step in a direct orbit calculation for Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Proposition 7.5.1, p. 122. The unit is the input
for the exterior-module freeness criterion. The group hypotheses isolate
the nonvanishing and exterior presentation needed for this calculation.
The statement does not assert the existence of a cap action or its freeness.
