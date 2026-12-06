# Uniform polynomial approximation of translated ball polynomials

Let \(T\) be a regular action of the complex Levi subgroup on the coefficient
space. Regularity expresses \(T\) as a finite sum of fixed operators scaled by
polynomials in the entries of a matrix and its inverse. Assume the weight \(W\)
comes from applying \(T\) to the Levi trivialization of the reflection section.

For a form-preserving matrix \(a\), write \(y=a^{-1}\cdot z\) and let \(J(a,y)\)
be the Levi factor of the ball action. The theorem
`exists_ballInducedOperator_uniformPolynomialLimit` represents the translate of
a weighted polynomial \(p\,v\) by a function in the uniform closure of the
vector-valued polynomials on the closed ball. On the open ball its value is
\(T(J(a,y))(p(y)v)\). Applying `ballWeightedToLp` to this function gives the
translate in the weighted \(L^2\) realization.

The proof uses the scalar polynomial closure under substitution for both the
coordinates of \(y\) and the entries of \(J(a,y)\). The identity
\(J(a,y)^{-1}=J(a^{-1},z)\) gives the same conclusion for the inverse entries.
Taking the finite sum from regularity and multiplying by fixed vectors gives
an element of the vector-valued polynomial closure. The reflection-section
equivariance identity identifies its weighted image with the induced
operator almost everywhere.
