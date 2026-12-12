# A noncentral factor after translating a principal unit

Let \(K/F\) be an extension of \(p\)-adic fields and let \(z\) be a
principal unit of \(K\) outside \(F\).
`cyclicInductionPrincipalUnitFactor` constructs a principal unit
\(\eta\) of \(F\) and a nonzero \(x\) of positive order in \(K\)
such that \(z=\eta(1+x)\) and \(F(x)=F(z)\). For every factorization
\(x=\delta y\) with \(y\) a principal unit, \(\delta\) lies outside
\(F\). This is the scalar-translate part of the reduction in
Waldspurger VII.4. The minimality condition there is supplied by the
minimal factorization of \(x\). [Waldspurger (1991), §VII.4](https://doi.org/10.4153/CJM-1991-049-5)

The proof minimizes \(|z-a|_K\) over the compact integer ring of \(F\).
The competitor \(1\) and the ultrametric inequality show that a
minimizer \(a\) is a principal unit. Set \(\eta=a\) and
\(x=(z-a)/a\). The two elements generate the same simple field by
translation and multiplication by scalars from \(F\).
If \(\delta\) belongs to \(F\), then \(a+a\delta\) belongs to the
base integer ring and
\(\lvert z-(a+a\delta)\rvert_K=\lvert a\delta\rvert_K\lvert y-1\rvert_K
<\lvert z-a\rvert_K\), contradicting minimality.

The valuation comparison lemmas reflect the strict unit-ball condition
under the base inclusion and identify the radical of the integral
closure with the strict unit ball in the upper field.
