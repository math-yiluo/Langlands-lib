# Determinant-weighted normalized constant terms in stages

For a nonarchimedean local field \(F\), let \(S\) refine a block shape \(B\)
and let \(\kappa:F^\times\to S^1\) be a continuous character. The determinant-weighted
normalized constant term of a Schwartz–Bruhat test for the flattened
parabolic agrees with first taking the constant term for \(B\) and then
the product-Levi constant term for \(S\). The value is evaluated in the
inner Levi coordinates of the flattened Levi. The compact averages use Haar
probability, and each radical measure gives its integral subgroup volume one.

The determinant covariance of the outer constant term cancels the determinant
weight in the inner compact average, leaving the value at the unaveraged
Levi argument. The outer half-modulus is trivial on the product of the
inner radicals. The remaining iterated radical integral then equals the
flattened radical integral by Fubini and `refinementRadicalHaar`. The full
scalar agrees by `LocalFieldData.flattenedLeviHalfModulus`.
