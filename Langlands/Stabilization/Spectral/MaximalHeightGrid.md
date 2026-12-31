# A dimension bound from maximal parabolics

Fix a standard parabolic $Q$ of an affine group scheme locally of finite type over a number field and a standard parabolic family `fam`. Write $J$ for the relative simple roots of $Q$. For $j\in J$, let $P_j$ be the standard maximal parabolic obtained by omitting $j$ from the full set of simple roots. Then $Q\le P_j$.

For a continuous rationally invariant function $f$ on the adelic group, write $C_R f$ for its constant term at $R$. The space `relativeHeightModes` for $C_R f$ is spanned over $\mathbb C$ by the functions
$$
b\longmapsto \sqrt{\delta_R(b)}\,C_R f(z_R(b)g)
$$
in the relative coroot chart of $R$, as $g$ varies over the adelic group. Here $z_R$ is the split section and $\delta_R$ is the relative split coordinate density.

`MaximalHeightGridStatement` fixes finite-dimensional spaces $W_j$ of scalar functions in the respective charts of $P_j$. There is a single finite-dimensional space $V$ in the chart of $Q$, of dimension at most $\prod_{j\in J}\dim W_j$, containing the modes for $C_Q f$ for every $f$ whose modes for $C_{P_j} f$ belong to $W_j$ for all $j$. There is no vanishing hypothesis on smaller constant terms. The product is one when $J$ is empty.

This is a derived dimension estimate. Transitivity of constant terms gives restrictions in each maximal direction, up to nonzero density factors. The directions span the chart of $Q$, so taking a finite evaluation set in each $W_j$ gives a product bound. In particular, common bounds polynomial in a parameter at the maximal parabolics give a polynomial bound at $Q$ for a fixed family.
