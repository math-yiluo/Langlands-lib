# Uniqueness of absolute exponential-polynomial series on a real ray

`HasFiniteExponentSuperlevels` requires finitely many nonzero polynomial
coefficients above each real-part threshold on the exponents.

`eq_zero_of_eventually_hasSum_exponentialPolynomial_zero` proves that an
absolutely summable series with this property, distinct active exponents,
and bounded polynomial degree has zero coefficients if its sum is
eventually zero on a real ray. Given any nonzero coefficient, finiteness
above a threshold below its exponent gives a largest real part and a
strict gap below it. Dividing by the corresponding real exponential
reduces the terms at that real part to imaginary frequencies. The
vanishing theorem in `ExponentialPolynomialLeadingVanishing` makes their
coefficients zero, contradicting maximality among the nonzero terms.

The result derives a real-ray uniqueness argument from the leading
vanishing estimate. It is the one-dimensional step for comparing
exponential-polynomial coefficients in the wall expansions of Casselman
and Miličić, *Asymptotic behavior of matrix coefficients of admissible
representations*, Duke Math. J. 49 (1982), §6.
