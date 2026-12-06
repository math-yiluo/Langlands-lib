# Restricting scalar-central actions to the determinant-one group

Let \(U\) be the signature unitary group in positive dimension and \(S\) its
determinant-one subgroup. `signatureDetOneRestrict` restricts an action by
bounded complex-linear operators along the inclusion \(S\to U\).
If the scalar circle acts through \(c\), the action of \(zI\,s\) on a vector
is \(c(z)\) times the action of \(s\).

Every \(g\in U\) has such a decomposition. Thus the closed invariant
subspaces of an action agree with those of its restriction, and linear
intertwiners between actions with the same \(c\) can be tested on \(S\).
For a subgroup \(K\subseteq U\) containing the scalar circle, the
decomposition of an element of \(K\) has \(s\in K\cap S\).
The orbit spans for \(K\cap S\) and \(K\) therefore coincide. This also
identifies their finite-vector conditions.

If \(c\) is continuous and the restricted action is jointly continuous,
the scalar formula gives joint continuity after pullback. The product of
the open quotient cover with the identity on the representation space is
a quotient map, so joint continuity descends. The converse follows by
composition with the inclusion.

When \(c\) has unit norm, unitarity on \(U\) is equivalent to unitarity on
\(S\). Under joint continuity the matrix coefficient norms are unchanged by
the scalar circle, so the determinant-one \(L^p\) condition is equivalent to
the one on \(U\) with the pushed-forward product measure. This uses a
probability measure on the circle and an s-finite measure on \(S\).
