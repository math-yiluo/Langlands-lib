# Summability of the spherical Iwasawa weight

Let \(F\) be a number field and let \(\rho\) be the half-sum of the
positive roots of the upper triangular Borel in \(\mathrm{GL}_r\).
If \(\lambda_i-\lambda_{i+1}>1\) for each adjacent pair,
`adelicBorelWeight_summable` proves that the Iwasawa weight of exponent
\(\lambda+\rho\) is summable on \(B(F)\backslash\mathrm{GL}_r(F)\),
evaluated at the diagonal images of the representatives given by
`Quotient.out`.

The proof uses the logarithmic Iwasawa vector \(z\) and its prefix sums
\(p_k=\sum_{j<k} z_j\). The product formula gives \(p_r=0\).
The inverse Iwasawa norm product over each complementary tail is
uniformly bounded above on rational matrices. Taking logarithms gives
a uniform upper bound \(L\) for the proper prefix sums. Group the cosets by the integers
\(\lfloor L-p_k\rfloor\) for \(0<k<r\). Within each group, every
coordinate of \(z\) is within two of the corresponding coordinate of
the logarithmic vector \(z^0\) of a chosen coset in that group. The
weight is therefore at most a fixed multiple of its value on \(z^0\).

The theorem `adelicBorelBandCounting` bounds the cardinality of each
finite subset of this group by a constant times the inverse diagonal
modulus at \(z^0\). The modulus has exponential weight \(2\rho\),
so the resulting mass bound has exponent
\(\sum_j(\lambda_j-\rho_j) z^0_j\). Summation by parts rewrites this
exponent as \(\sum_{k=1}^{r-1}(\lambda_{k-1}-\lambda_k-1)p_k^0\).
Every coefficient in this sum is positive, which bounds the mass of
each group by a fixed constant times a product of geometric terms in
the band indices. The formal proof uses extended nonnegative real sums
to pass from the estimates on finite subsets to each fiber and to
sum over the product of the band indices. The finite total sum yields
real summability.
