# Truncated series with rational exponents

For a prime $p$ and a commutative ring $R$, `CartierSeries.C p R` consists of series with coefficients in $R$ and exponents in $\mathbf Z[1/p]\cap[0,p)$, with support well ordered in the **reverse** of the usual order. For example, the exponents $1,1/p,1/p^2,\ldots$ are allowed together. The definitions of the ring and of coefficientwise maps use a natural number cutoff without a primality assumption. `Allowed p q` tests $q\geq0$ and $qp^n=m$ for some natural numbers $n,m$.

This auxiliary model is motivated by the fractional exponents in Fontaine, *Groupes p-divisibles sur les corps locaux*, Chapter II, §6, pp. 111–113, and their use in Chapter III, §5.2, pp. 155–157. The support condition here comes from Mathlib's `HahnSeries`. No identification with a smaller algebra defined by a bound on digit sums is asserted.

`series` restricts the Hahn ring to allowed exponents. The ideal `tailIdeal` consists of series with all coefficients below $p$ zero. The nonnegativity of the exponents makes this condition stable under multiplication by arbitrary elements of `series`. The quotient is `C`, and `cut` is the quotient map. `coeff` gives the coefficient at any rational exponent, extended by zero at and above $p$. These coefficients determine the class by `ext`. Conversely `ofCoeff` forms a class from a coefficient function with allowed, reverse well ordered support.

For $q<p$, `coeff_mul` gives
$$
[x y]_q=\sum_{i\in\mathbf Q}[x]_i[y]_{q-i}.
$$
The Hahn antidiagonal is finite, and projection to its first coordinate is injective because the sum of the two indices is fixed. `finite_pairs` supplies finiteness even before multiplying the coefficients. `map` applies a ring homomorphism coefficientwise and descends because it preserves vanishing below the cutoff.
