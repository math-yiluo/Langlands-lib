# Modular change of variables in a compact factorization

Let \(G=HK\) with \(H\) a closed subgroup and \(K\) a compact subgroup.
The function `iwasawaModularFactor` sends \(hk\) to \(\Delta_H(h)\), using
Mathlib's convention for the modular character. It is the square of
`modularIwasawaWeight` and is continuous and left covariant under \(H\).

When \(G\) is locally compact, Hausdorff and second countable with its Borel
structure, take a left Haar measure \(dk\) on \(K\). For a nonnegative
Borel function \(\phi\) with the same covariance,
`lintegral_compact_mul_right_of_modularCovariance` gives
\[
\int_K\phi(ky)\,dk=\Delta_G(y)\int_K\phi(k)\,dk .
\]
The compact factorization expresses ambient left Haar measure as a positive
multiple of the image of product left Haar measure. In that product integral,
the factor \(\Delta_H(h)\) changes left Haar measure on \(H\) to its inverse
right Haar measure. A fiber normalizing function then integrates to one on
each fiber. Translating this function contravariantly to \(\phi\) preserves the
fiber normalization and leaves the ambient right-translation factor
\(\Delta_G(y)\).

This identity is derived from `CompactFactorizationHaar`,
`HaarInversionDensityProof`, `QuotientNormalizingFunction`, and the scalar weight
of `ModularIwasawaAveraging`. It supplies the compact integration rule used when
passing to opposite coordinates in Bernstein–Krötz, *Smooth Fréchet
Globalizations of Harish-Chandra Modules*, arXiv:0812.1684v3, Theorem 12.2,
pp. 57–58.
