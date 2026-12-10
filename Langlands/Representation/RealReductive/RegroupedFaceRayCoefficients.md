# Polynomial coefficients of a regrouped face expansion

`CoefficientExpansion.affineRayPolynomial` restricts a coefficient polynomial to
the affine split ray \(T+tH\). Its degree is bounded by the total degree of the
original polynomial.

`CoefficientExpansion.regroupedFaceRayCoefficients` derives a coefficient-level
identity from the regrouping of restricted exponents in Langlands, *On the
Classification of Irreducible Representations of Real Algebraic Groups* (1973),
Section 4, pp. 65–66. It assumes agreement of the half-sums on the ray
direction, that \(T\) has zero projection onto the face split space, and that
the affine ray eventually lies in the open minimal chamber. In each
restriction fiber, the \(n\)-th polynomial coefficients along the ray are
absolutely summable after multiplication by the exponential weights at
\(T\). Their sum is the \(n\)-th coefficient of the face polynomial along
the ray through zero with the specified compact factors and Levi element
\(\exp T\).

The proof cancels the common ray exponential in the regrouping identity.
Lagrange interpolation at one more sample than the common degree bound
expresses each polynomial coefficient as a fixed finite linear combination
of evaluations. Absolute convergence and the sum identity then follow from
their counterparts at those samples.
