# Exact valuation shells and ideal boxes

`Langlands.Global.IdealCount.ValuationShellStatement` is a discrete
inclusion-exclusion formula for functions of the valuations of finitely
many coordinates. The parameters $q_i$ are real numbers between zero and
$1/2$. In the intended application each $q_i$ is the reciprocal of a residue
field cardinality. Give the integral ring in that coordinate additive mass
one. The box of points with valuation vector at least $b$ then has mass
`powerMass` $=\prod_i q_i^{b_i}$. The points with valuation vector exactly
$b$ have mass `shellMass` $=\prod_i q_i^{b_i}(1-q_i)$.

The statement asserts that the shell weights sum to one and gives the
following expansion for any real function $H$ whose shell integral sums to
$m$. There are coefficients $d_a$ and exponents $e_a$ such that

$$H(y)-1=\sum_{a:e_a\le y} d_a,\qquad
m-1=\sum_a d_a\prod_i q_i^{e_a(i)}.$$

Both are unconditional sums. The absolute sum on the right of the second
identity is bounded by $3^{|W|}$ times the shell integral of $|H-1|$.
This bound is uniform in the residue cardinalities for a fixed number of
coordinates. It lets one test convergence of local corrections before
expanding them into boxes.

The origin of the formula is the difference of the two nested boxes at
exponents $b_i$ and $b_i+1$ in each coordinate. On replacing subtraction by
addition for an absolute estimate, the factor $1-q_i$ becomes $1+q_i$,
which is at most $3(1-q_i)$. The argument concerns discrete weights and
requires no choice of local fields.
