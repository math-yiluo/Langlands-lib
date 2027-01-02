# Central differences on one-sided coefficient supports

The construction is the geometric-series inverse for a translation,
applied to the coefficient model of the supported smooth dual. It explains
how a central annihilator can be invertible on both terms of the middle
functor of a support cover.

Fix a central element $z$ of a topological group $G$ and a support
condition $S$. The hypothesis `S.Ray z` says that each allowed set $s$
misses $z^{-n}$ for all sufficiently large natural numbers $n$, and that
$\bigcup_{n\ge 0} s z^n$ is allowed. For a complex scalar $c$,
`centralDiff` is the natural endomorphism $1-c\rho_X(z)$ on the smooth
category. Centrality gives equivariance, and naturality follows from the
intertwining identity.

For $\ell\in D_S(X)$ the vector map `Ray.inverse` is given by
$$
R\ell(x)=\sum_{n\ge 0} c^n \ell(\rho_X(z^n)x).
$$
The terms are eventually zero for each vector by applying the first ray
condition to its coefficient support. Thus the finite-support sum is
linear in $x$. An open stabilizer for $\ell$ also fixes $R\ell$ because
$z$ is central. If $s$ is the support of $g\mapsto\ell(\rho_X(g^{-1})x)$,
the coefficient of $R\ell$ at $x$ is supported in $\bigcup_{n\ge 0}s z^n$,
so the second ray condition keeps the form in $D_S(X)$.

`Ray.diff_inverse` subtracts the series with its index shifted by one,
using a finite truncation beyond the last nonzero term. The other order
of composition gives the same result by equivariance of the difference
operator. Hence `Ray.isIso_map` gives an isomorphism on the supported dual
for every smooth $X$. If $c\ne 0$, the factorization
$$
1-c\rho(z)=(1-c^{-1}\rho(z^{-1}))(-c\rho(z))
$$
gives the same conclusion under `S.Ray` for $z^{-1}$. Thus when the two
support conditions satisfy the ray hypotheses in opposite directions,
`Ray.middle_isIso` gives invertibility on their direct sum.
