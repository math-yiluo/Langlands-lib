# Small coefficients of torsion series

For a prime $p$ and a commutative ring $R$ of characteristic $p$, the
fractional series ring `CartierSeries.C p R` satisfies
$$
[T^{p^n q}]x^{p^n}=([T^q]x)^{p^n}
\qquad (0\le q,\ p^nq<p).
$$
The proof of `coeff_pow_prime_pow` derives this formula from the finite
convolution at a fixed exponent in `CartierSeries`. It avoids any need to
commute Frobenius with an infinite sum.

Split $x$ into the restrictions to exponents strictly below $q$, equal to
$q$, and strictly above $q$. Each support remains partially well ordered for
the reverse order. By additivity of iterated Frobenius we can take powers
separately. Induction on the positive power $m$ shows that the lower and
upper parts have their $m$th powers supported strictly below and strictly
above $mq$, respectively. For the middle part each convolution at $mq$
has just one possible contributing pair. Induction gives the stated formula
since all intermediate exponents are below the cutoff.

If $R$ is Noetherian, $x_0=1$, and $x^{p^n}=1$, then `projectable_of_pow_eq_one`
gives `Projectable x`. Every coefficient of positive exponent less than
$p/p^n$ has zero $p^n$th power, so all these coefficients lie in the
nilradical. The nilradical is nilpotent by Noetherianity.
