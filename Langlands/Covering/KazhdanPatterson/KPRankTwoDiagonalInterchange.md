# Interchanging a diagonal sum with two integrals

Take a finite measure $\mu$ on $Y$, an s-finite measure $\nu$ on $X$ and a countable index set. For terms $q_j$ on $Y\times X$, `cutoffSeries` is

$$\sum_j\int_X\int_Y q_j(y,x)\,d\mu(y)\,d\nu(x).$$

`DiagonalControl` records properties of a family of nonnegative real terms viewed in $\mathbb C$. Each term is measurable. For each $y$, the series is summable for almost every $x$ and its sum is integrable in $x$. Finally the function obtained by integrating the sum in $x$ has the same integrals over measurable subsets of $Y$ as some integrable function. These conditions are designed for the two equal-test cases of the continuous spectral diagonal.

`diagonal_interchange` assumes that the measurable mixed terms $q_j$ have norms bounded by the sum of the corresponding terms of two families satisfying `DiagonalControl`. It proves finiteness of the sum of the integrals of their norms on the product, integrability of each term and equality of `cutoffSeries` with the integral in $y$ of the integral in $x$ of the sum.

The proof first recovers integrability from equality of set integrals. Restrict to the sets where the measurable function has norm at most $n$. On each such set both functions are integrable, so uniqueness gives equality almost everywhere there. The sets exhaust $Y$. Next `spectral_mass` uses positivity to pass the real part through the series and integral, recovering the nonnegative integral of the sum of norms. Tonelli and the preceding integrability give finite total mass for each diagonal family. Domination gives the same finiteness for the mixed terms. The norm of the sum is bounded by the sum of norms, so Fubini, `integral_tsum` and Fubini in reverse order give the identity.
