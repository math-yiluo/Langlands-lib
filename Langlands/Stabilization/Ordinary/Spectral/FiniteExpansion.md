# Separation from finite expansions at each radius

This is an alternative analytic implication for the proof of Proposition 4.2 in Arthur, *A stable trace formula III*, §4. Arthur first obtains a uniform strip in Lemma 4.1 (pp. 44–45), then uses the multiplier estimate and powers in (4.3)–(4.6) (pp. 48–50, 53). Schwartz densities from Lemma 4.3 (pp. 54–55) give the two vanishing limits on pp. 60–61. Here `LeviEstimate` contains the truncated comparison with proper Levi height expansions on a fixed strip. The discrete side is treated by **finite interpolation after truncation**.

`Multiplier.FiniteExpansion Z B d` assumes that for each $t\geq 0$ the coefficients $d_t(\kappa)$ have finite support and every smooth invariant test $g$ supported in a ball of positive radius satisfies
$$
 B_t(g)=\sum_{\kappa}\widehat g(z_\kappa)d_t(\kappa).
$$
The transform is the positive-exponent Fourier–Laplace integral for Euclidean volume. The $z_\kappa$ represent distinct Hermitian orbits for a finite group. There need be no common strip containing the supports for different $t$.

`LeviEstimate.zero_of_finite` assumes this expansion, `LeviEstimate` at $\tau$ with positive exponential rate, and $d_t(\omega)=0$ for nonnegative $t\ne\tau$. It concludes $d_\tau(\omega)=0$.

1. `LeviEstimate.widen` enlarges the strip to contain the target. The same Levi families satisfy the weaker real-part bounds, their evaluation is unchanged and the transform bound on the larger strip restricts to the original one.
2. Choose peaking powers $a_n$ for $z_\omega$ on that enlarged strip. `LeviEstimate.filtered_limit` gives a finite set $S$ of nonnegative radii containing $\tau$ for which the sum of $B_t(g*a_n)$ tends to zero for each fixed test $g$.
3. `FiniteExpansion.isolate` uses `Representatives.finite_filter` on the union of the supports for $t\in S$. Choose $g$ with $\widehat g(z_\omega)\ne0$ and all other values in this finite set zero. The expansion and the convolution identity give $B_t(g*a)=\widehat g(z_\omega)\widehat a(z_\omega)d_t(\omega)$ on $S$ for every bounded test $a$ of positive support bound.
4. For every positive $n$ the sum is therefore the constant $\widehat g(z_\omega)d_\tau(\omega)$. Uniqueness of the limit proves the claim.

The fixed multiplier can have arbitrarily large support depending on $S$. Only the powers must have a tail bound at the chosen cutoff. This argument neither proves the uniform strip of Lemma 4.1 nor supplies an automorphic realization of the two hypotheses.
