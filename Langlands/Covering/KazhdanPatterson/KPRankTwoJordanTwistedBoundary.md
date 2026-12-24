# Character cancellation at a shifted Jordan boundary

For a continuous compactly supported test $f$ on the adèles times a compact space $X$, set $t=\operatorname{splitIdele}(\beta(k)-2r)$ at $k\in X$. The value `jordanTwistedBoundary` is
$$
 |t|\int_{\mathbb A^1} \chi(u) f(tu,k)\,d\nu(u).
$$
Here $\mathbb A^1$ denotes the norm-one idèles. Assume that $\chi$ is continuous and unitary, trivial on principal idèles and nontrivial on the norm-one subgroup. Use Haar measures giving covolume one to the principal idèles in this subgroup and to the field in the additive adèles.

This is the compact parameter version of the cancellation in `KPRankTwoJordanTwistedAverage`. For continuous $\beta$, the shifted norms tend uniformly to zero. Curry $f$ into a compactly supported function with values in $C(X,\mathbb C)$ and apply the twisted average limit. Evaluating at $k$ has norm at most one and commutes with the Bochner integral, giving uniform convergence of the boundary values to zero. For second countable $X$ with its Borel structure and any finite measure, the integral over $X$ also tends to zero. Joint continuity gives measurability of the parameter integrals, and the uniform estimate supplies the eventual bound one for dominated convergence.
