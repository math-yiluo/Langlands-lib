# Numerical comparison at a signed transfer row

`SignedNormChecksStatement` works over a characteristic-zero nonarchimedean
local field $F$ with a finite extension $E$ and involution $\sigma$.
The group $H$ is embedded onto the fixed group of $\theta=$ `glTwist`,
with two-sided Haar measure $\nu$. The space $T$ embeds onto the skew
matrices by $i$, compatibly with conjugation. Both embeddings give the
subspace topology. The chart $e$ at zero realizes the matrix exponential
on its source. The pairing $\beta$ is the nondegenerate signed trace form,
$d(x)$ acts by commutator with $i(x)$ and $\psi$ is a unitary additive
character of $F$.

Take an orbital row $R$ with points $x_k$. Suppose that for a common
$t\in F^\times$, all $t x_k$ lie in the chart source and each $e(t x_k)$
is twisted conjugate in the ambient general linear group to some $y$
whose twisted norm $y\theta(y)$ has separable minimal polynomial over $E$.
Then the orbits of $x_k$ are closed and there are positive real masses
for the terms in `SelfDualMass` with $\psi,\beta,e,d(x_k)$.

Take any nonzero complex masses $r_k$ satisfying this same normalization.
Let $A_j$ be any finite family of comparison rows whose terms have mass
one and points $x_{jk}$ with $i(x_{jk})$ separable over $E$. For coefficients
$a_j$, the `RowChecks` conditions for $R-\sum_j a_j A_j$ hold exactly when
for every $z\in T$,
$$
\sum_{k\, :\, z\in H x_k} \frac{R_k.\mathrm{weight}}{r_k}
 =\sum_j a_j \sum_{k\, :\, z\in H x_{jk}} (A_j)_k.\mathrm{weight}.
$$

This internal criterion uses the square of a fixed representative to
recover separability of the Lie point from the twisted norm. The chart
already guarantees invertibility of its exponential. The comparison then
comes from grouping the self-dually normalized orbital terms by orbit.
The equality of the numerical sums is a condition on the given weights.
