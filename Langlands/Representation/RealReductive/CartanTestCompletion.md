# Extending bounds from compactly supported tests

`extend_test_bounds` isolates the approximation argument for the compact
Cartan estimate of Wallach, *Real Reductive Groups I* (1988), 7.4.5–6,
printed pp. 246–247, on the larger smoothness domain of Bouaziz,
*Intégrales orbitales sur les groupes de Lie réductifs* (1994), §3.2,
printed pp. 579–580. Write $S$ for the regular set and $U$ for the set
where no noncompact imaginary positive root character is one. Both are
open by continuity of finitely many root characters, as shown in
[RhoCoverExponentialDerivatives](RhoCoverExponentialDerivatives.md), and $S\subseteq U$.

For each lifted parametrization $p_x$, the preimage of $S$ is dense. Indeed,
for each positive root $\alpha$ choose a direction $Y$ with nonzero root
value by projecting onto the Cartan of $^0G$. If the character were one
on a parameter neighborhood of $Z$, then on $Z+tY$ it would have zero
derivative at $t=0$. The exponential formula gives instead its nonzero value
at $Z$ times the nonzero root value on $Y$. Intersect the finitely many
open dense complements. Consequently a uniform word derivative bound on $S$
for a function smooth on $U$ holds on $U$ by continuity of its pullback
at zero in each parametrization.

Consider a map $L$ from the Schwartz submodule to functions on the cover
that respects differences on $S$. Assume smooth extension to $U$ and finite
seminorm bounds on $S$ for compact tests. Let $a_j$ be compact tests
converging to $f$ in the Schwartz seminorms with $L(a_j)$ converging to
$L(f)$ on $S$. Choose smooth extensions $E_j$. For any word, locality and
subtraction identify the derivative of $E_j-E_k$ on $S$ with that of
$L(a_j-a_k)$. Its bound extends to $U$. By the triangle inequality the
finite sum of seminorms of $a_j-a_k$ is controlled by the sums for $a_j-f$
and $a_k-f$. Hence every word derivative is uniformly Cauchy on $U$.

Apply `exists_rhoCoverSmooth_limit`. The empty word identifies the smooth
limit on $S$ by uniqueness of pointwise limits. For each word, bound the
seminorms of $a_j$ by those of $f$ plus those of $a_j-f$ and pass to the
limit. Locality identifies the resulting estimate with the estimate for
$L(f)$ on $S$, with the same constant and seminorms.
