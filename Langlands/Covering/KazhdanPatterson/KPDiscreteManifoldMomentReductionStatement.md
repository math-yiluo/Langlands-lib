# Signed moments from integrated unitary representations

`KPDiscreteManifoldMomentReductionStatement` describes how a Lie group can
supply the infinite factors in
[`KPDiscreteSquareComparison`](KPRankTwoDiscreteMomentStatement.md).
Let $G$ be a second countable Hausdorff Lie group modeled on a
finite-dimensional real manifold with corners, with a left Haar measure.
For every covering or linear index $k$ choose a continuous irreducible
unitary representation $\sigma_k$ of $G$. On complex smooth compactly
supported tests $t$, put
$$
 A_k(t)x=\int_G t(g)\sigma_k(g)x\,dg,\qquad
 B_k(t)=A_k(t)^* A_k(t).
$$
Assume $B_k(t)$ is trace class for all $k,t$. For given finite coefficients
$p_f(k)$, real labels $d_k$ and phases $|z_l|=1$, assume the outside Hecke
moment identities at each real label $r$ with distinguished coefficients
$$
 \mathbf 1_{d_k=r}\,s_k p_f(k)\operatorname{tr} B_k(t),
 \qquad s_i=1,\quad s_l=-z_l.
$$
Then the squared-norm comparison holds for $p$.

This is an internal analytic step in discrete trace separation. It extends
the column argument of `ArchimedeanUnitaryCharacterSeparationReduction` to
smooth manifold tests, allowing the Lie group to be a covering group.
The intended columns are $A_k(t)e_j$ in an orthonormal basis. Left translation
acts on their values, and unitary equivalence preserves the sum of their
squared norms. The statement assumes the signed trace identities themselves.
