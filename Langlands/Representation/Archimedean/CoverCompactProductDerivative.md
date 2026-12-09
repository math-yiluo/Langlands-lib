# Products of compact one-parameter subgroups

`compactLieAlgebraLinearEquiv` identifies the compact part of the reductive Lie
algebra with its image in the ambient real algebra. The map is induced by the
inclusion into the ambient algebra.

For any ordered real basis of the compact Lie algebra,
`exists_coverCompactOneParameter_factorization` factors a lifted compact
one-parameter subgroup near zero into the ordered product of the lifted basis
subgroups. The derivatives of the time coordinates at zero are the basis
coordinates of the given Lie direction. The proof uses the local inverse of the
product exponential coordinates from `ProductCoordinates`. Differentiating the
inverse relation at zero gives the identity derivative. The products project to
the desired curve in the ambient algebra. Both lifted curves start at the
identity and lie locally in a covering neighborhood where the projection is
injective.

`hasDerivAt_coverCompactRightTranslate_basis` uses this factorization to
calculate the supremum-norm derivative of right translation on continuous
functions from the continuous pointwise derivatives in the basis directions.
The chain rule supplies the time coordinates as scalar coefficients, and the
ordered product rule adds the resulting derivatives.
