# Solutions of monic constant-coefficient equations on real intervals

`constantCoefficientLineODE` writes a smooth complex-valued solution of
\(p(d/dt)f=0\) on an open interval as a linear combination of
\(t^{m_j}e^{r_jt}\). Here \(r_j\) runs through an ordered list of roots of the
monic polynomial \(p\), and \(m_j\) counts the earlier occurrences of \(r_j\)
in that list. The order can be chosen for the polynomial before choosing the
interval or the solution.

The proof uses the factorization of \(p\) over \(\mathbb C\). Applying each
successive prefix of its factors to \(f\) produces the coordinates of the
bidiagonal system in `PolynomialExponentialLimitOneDim`. Multiplication by
the inverse matrix exponential gives a function with zero derivative on the
interval. The first coordinate of the resulting flow has the asserted
expansion by `PolyExpLimit.sol_eq_sum_mono`.
