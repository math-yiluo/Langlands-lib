# The Weyl discriminant index on the identity component

`RealReductiveGroup.weylDiscriminant_eq_coeff_adjointDifference_at_rank`
identifies the coefficient index in `weylDiscriminant` with the Lie algebra
rank. The discriminant uses the first nonzero coefficient on the identity
component, so the index can be determined there for any of the linear real
reductive realizations, including the zero Levi.

The proof uses the polynomial numerator of the adjoint difference and the
trailing degree at small exponentials of Lie regular elements, as in
`RegularFixedCartan`. Coefficients below the rank vanish on all exponentials
by analyticity along exponential lines and density of Lie regular elements.
An analytic curve from the identity to each point of the identity component
extends this vanishing to that component. A small exponential in a Lie
regular direction has a nonzero coefficient at the rank. The definition of
the least index then gives the formula at each group element.
