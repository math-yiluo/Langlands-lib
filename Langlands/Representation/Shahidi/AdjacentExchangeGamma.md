# The adjacent swapped integral on an exchange seed

Write \(r=m+1\) for the smaller rank. `HasAdjacentExchangeGamma` asks for the unequal-rank JPSS equation with the Hermitian smooth dual of the smaller representation. It asks for a larger model containing every transported coefficient of the given larger Whittaker functional, to account for the two expressions for the larger rank.

Under the measure and representation hypotheses of `adjacentSwappedJacquet_eq_gamma`, the Levi-stabilized swapped value on a rectangular exchange seed is
\[
 \omega_1(-1)^{r+1}\,\Gamma(q^{-(1-s)})\,\kappa\,
 \ell_1(v_1)\ell_2(v_2)\int \phi_{\rm phased}(Z)\,d\mu_I(Z).
\]
Here the reflected gamma value is regular, the first Whittaker value is nonzero, and the second Whittaker coefficient has a compact scalar cover. The first representation is irreducible, admissible and supercuspidal with a normalized positive invariant pairing. The measure hypotheses include row self-duality and `AdjacentNormalization`.

The proof of `adjacentExchangeColumnIntegral_eq_gamma` identifies the model scalar at minus the identity by evaluation on the Hermitian dual of the first vector. Complex conjugation preserves that sign. Smoothness of the larger vector first gives a threshold for the smaller test level. Once a test has been chosen, its smoothness provides a common averaging level. The quotient unfolding `adjacentExchangeColumnIntegral_eq_quotient` supplies convergence for every column and spectral parameter and separates the first Whittaker value. Apply `adjacentPhasedQuotient_eq_gamma` to the remaining quotient integral.

Finally `exists_adjacentExchangeColumnIntegral` permits the test level to exceed both required thresholds and the column subgroup to contain the resulting compact box. Its additional exchange sign changes the exponent from \(r\) to \(r+1\).
