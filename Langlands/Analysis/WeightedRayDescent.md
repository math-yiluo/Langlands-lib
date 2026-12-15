# Polynomial weights in descent along rays

`HasRayDescent` describes a function $f$ evaluated on points $p(x)$ of a monoid, with a real height $h(x)$ and normalizer $s(x)$. It isolates a geometric condition for estimates on a chamber by means of finitely many directions $t_i$ and model functions $g_i$.

For each positive length $n$, beyond a height threshold the point must be the endpoint of a segment $t_i^k z$ with $0\le k\le n$. Its earlier samples must each be represented at a height lower by at least one and at most a fixed amount. Along the segment the normalizer has the form $bq_i(k)$ with a common positive $b$. At all its samples the difference of $f$ and $g_i$ must be bounded. The threshold, bound on height loss and error bound may all depend on the length.

`HasRayDescent.exists_bound` assumes nonnegative height, positive scales, boundedness of $f$ at bounded heights, and contraction relative to finite samples for the models divided by $q_i(k)$. For any natural $d$ for which $(1+h)^d/s$ is bounded, it proves a uniform bound for

$$\frac{(1+h(x))^d}{s(x)}\,|f(p(x))|.$$

For fixed segment length, at sufficiently large endpoint height the polynomial weight at the endpoint is at most twice the weight at any earlier sample. This follows from $(1+D/(1+y))^d\to 1$ as the earlier height $y$ grows, with height loss bounded by $D$. Use the endpoint weight divided by $b$ as the common multiplier of the normalized model. The triangle inequality and bounded errors then give the hypotheses of `exists_bound_of_sample_contraction`. Bounded heights are covered directly. `HasRayDescent.exists_bound_of_exp` uses the exponential series bound for a single term to handle every $d$ if $s(x)\ge \exp h(x)$.
