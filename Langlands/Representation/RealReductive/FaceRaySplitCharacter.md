# The split derivative of a highest face coefficient

`faceRaySplitCharacter` compares a function and its derivative along affine
lines in the split component of a parabolic. Both functions have face
expansions with nonpositive real parts on the chosen ray. The active neutral
exponents belong to a common finite set separated by evaluation on that ray.

Fix the compact and Levi arguments. Let \(d\) bound the total degrees of the
neutral polynomials for the original function at those arguments. In a split
direction \(X\), the extracted degree-\(d\) coefficient of the derivative at
frequency \(\mu\) equals the original extracted coefficient times
\(\mu(X)-\rho_P(X)\). The neutral affine-ray polynomials of the derivative
also have degree at most \(d\) along the whole offset line.

The proof uses the common finite shifts of `affineFaceRaySampling` for both
expansions. At any degree \(D\ge d\), `affineLineHighestCoefficient` makes the
original polynomial coefficient independent of the affine offset. The
remaining dependence on the offset \(sX\) is the exponential of
\(s(\mu(X)-\rho_P(X))\). The derivative limit is continuous by
`affineLineCoefficientPolynomial`. Thus `pointwiseDerivativeLimitOn`
identifies that limit with the derivative of the original extraction.
Descending from the global degree bound of the derivative expansion gives
the bound at \(d\), where evaluation at offset zero gives the stated
identity.

For a matrix coefficient, `hasDerivAt_normalizedAffineFaceCoefficient`
gives the derivative along the offset by applying the Lie derivative to
the source vector. `continuous_normalizedAffineFaceCoefficient` supplies
the continuity of each derivative sample.

The shifted exponential is the one in Langlands, *On the classification of
irreducible representations of real algebraic groups* (1973), §4,
equations (4.4)–(4.5) in the UBC typesetting. The proof uses the
polynomial-exponential form of those expansions to extract its derivative.
