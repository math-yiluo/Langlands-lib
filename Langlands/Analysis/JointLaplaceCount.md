# A joint count from one analytic denominator

Let $U$ be any set of complex-valued functions on the real line. `HasLaplaceDenominator U B` requires $B\ge0$ and a disk of center $c$ and radius $r>0$ with a common denominator $D$. The function $D$ is analytic on a neighborhood of the closed disk of radius $2r$, has $D(c)=1$ and satisfies $|D|\le e^B$ on its boundary. Each $u\in U$ must have a meromorphic continuation $L$ of its convergent positive half-line Laplace transform. `ClearsLaplacePoles` requires that $L$ have nonnegative order outside the closed disk of radius $r$, and that $D L$ have nonnegative order inside that disk, including the boundary. Thus the condition allows removable singularities irrespective of the specified values at the points in question.

`HasLaplaceDenominator.count` gives a single finite set $S$ of rates and bounds $d_z\in\mathbb N$ satisfying

$$
\sum_{z\in S}(d_z+1)\le \frac{B}{\log 2}.
$$

In any presentation of any $u\in U$ as a finite exponential polynomial $\sum_z e^{tz}p_z(t)$ indexed by distinct rates, each nonzero coefficient polynomial has $z\in S$ and degree at most $d_z$. The result allows the original family to be infinite. It supplies no expansion for functions lacking a polynomial exponential presentation.

The estimate combines `IsHalfLineLaplaceContinuation.order_of_expPolynomial` with Mathlib's Jensen inequality `AnalyticOnNhd.sum_divisor_le`. The exact negative order of the transform at a nonzero coefficient forces the rate into the inner disk. There the denominator has finite order by connectedness and the normalization at the center. Additivity of meromorphic orders gives `ClearsLaplacePoles.degree_lt`, bounding the degree strictly by the order of the denominator. The proof chooses $S$ to be the support of the divisor of $D$ on the closed inner disk, finite by compactness, and $d_z$ to be the order minus one there. The divisor is nonnegative, so the total multiplicity equals its sum. Jensen's inequality for the two radii gives the displayed bound.
