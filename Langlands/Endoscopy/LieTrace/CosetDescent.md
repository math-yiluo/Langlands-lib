# Howe finiteness by local descent on normalized cosets

This criterion is derived from the reduction of characteristic functions in
Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques*,
IV.1 and IV.3–IV.7, pp. 54–59. It separates the finite rank argument from
the geometry that produces the local recurrence.

For a family \(D=(D_i)\) of linear forms on Schwartz–Bruhat tests on a
topological abelian group \(V\), let \(v_L(x)=(D_i(1_{x+L}))_i\) for each
compact open subgroup \(L\). Suppose such subgroups exist. The normalizations
\(d_n\) are iterates of an additive homeomorphism starting with the identity,
with \(d_n x\to0\) for every \(x\). Fix a function \(r:V\to\mathbb N\).

`CosetDescent` allows a refinement \(M\subseteq L\) depending on both \(L\)
and the nonzero point \(z\). It requires a compact neighborhood \(U\) of
\(z\) and a compact set \(K\) of nonzero points with \(r(w)<r(z)\) for all
\(w\in K\). For all sufficiently large \(n\), uniformly in \(x\) with
\(d_{n+1}x\in U\), one must have
\[
 v_M(x)\in\operatorname{span}_{\mathbb C}
 \{v_M(y)\mid d_n y\in U\cup K\}.
\]
Thus the scale decreases by one, and the auxiliary natural number allows
the new normalized centers to leave \(U\) in controlled directions.

`CosetDescentStatement` asserts that these hypotheses imply `HoweFinite D`.
For every open additive subgroup, the restrictions of the \(D_i\) to tests
invariant under that subgroup span a finite-dimensional space. Applying
this criterion to orbital integrals requires establishing the recurrence.
