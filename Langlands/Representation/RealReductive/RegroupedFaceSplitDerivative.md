# Split derivatives of regrouped face coefficients

Langlands regroups minimal-chamber exponents by their restriction to the
split component of a parabolic. The regrouped coefficients depend on an
element of the zero Levi. `CoefficientExpansion.regroupedFaceSplitDerivative`
gives their termwise derivative along a line \(T+sY\) in the complementary
split component, with the two compact factors held fixed. The line ranges
over an open set on which \(\exp(T+sY)\) belongs to the zero Levi and the
affine face rays satisfy the hypotheses for coefficient regrouping.
The source is Langlands, *On the Classification of Irreducible
Representations of Real Algebraic Groups* (1973), Section 4, pp. 65–67.

`affineRayCoefficientPolynomial` builds the coefficient of degree \(n\) in
the face-ray parameter as a polynomial in \(s\). Lagrange interpolation in
the ray parameter expresses it as a finite linear combination of restrictions
of the original polynomial to lines parallel to \(Y\). It therefore inherits
the original degree bound.

The regrouping result gives absolute summability and identifies the sum at
every point on the open line. The proof restricts to active exponents. Each
one differs from one of finitely many leading exponents by a real linear
form, so the imaginary frequencies in the line direction are bounded.
`Langlands.Analysis.polynomialExponentialLineDerivative` then yields the
derivative as the sum of differentiated terms in the restriction fiber.
This series is absolutely summable because the values are complex and the
summation is unconditional. The differentiated polynomials retain the
common degree bound. Repeating the argument gives smoothness on the open
line.
