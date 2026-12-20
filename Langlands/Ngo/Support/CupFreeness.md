# A free exterior action on cup cohomology

Let \(K\) be algebraically closed of positive characteristic different from
\(\ell\), and put \(F=\overline{\mathbf Q}_\ell\). Let \(G\) be a proper,
connected group scheme over \(K\) of dimension at most \(d\) admitting an
ample line bundle. Assume that for every ample line bundle on \(G\) there
is a trivialization of the Tate twist for which the \(d\)-th power of the
first Chern class is nonzero.

Suppose \(G\) acts on a proper scheme \(X\) over \(K\) with finite
scheme-theoretic stabilizer at each \(K\)-point. Fix a trivialization of
the Tate twist on \(X\) and an ample line bundle on \(X\). Use the cup
rings with their specified scalar maps `cupScalar`.

Then \(V=H_c^1(G,F)\) has finite dimension \(2d\). There is an algebra
isomorphism \(e:\bigwedge V\simeq H^*(G,F)\) extending the proper
comparison on generators. For any separated finite type product realization
\(Z=G\times X\) over the point with projections \(p,q\), and any finite
ordered basis \(b_i\) of \(V\), there is a linear coefficient equivalence
\(\kappa:H^*(Z,F)\simeq\prod_{J\subseteq I}H^*(X,F)\) with
\[
 z=\sum_J p^*e(B_J)q^*(\kappa(z)_J),
\]
where \(B_J\) are the exterior basis monomials for \(b\).

For a vector space \(W\) with basis \(b'_i\) on the same index set,
there exists a left \(\bigwedge W\)-module structure on \(H^*(X,F)\)
compatible with the scalar action and satisfying
\[
 \iota(b'_i)x=\kappa(a^*x)_{\{i\}},
\]
where \(a:Z\to X\) is the action. Every such module is free. In every
grading given by the canonical cup inclusions, the exterior monomial
indexed by \(J\) takes degree \(n\) into degree \(n-|J|\).

This is a derived step for Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Proposition 7.5.1, p. 122. The basis on \(W\) can be the dual
basis on \(V^*\). The statement leaves the identification with Tate cap
operators and the ample-class nonvanishing input separate. It asserts
module freeness and the degrees of the operators, without specifying a
homogeneous free basis.
