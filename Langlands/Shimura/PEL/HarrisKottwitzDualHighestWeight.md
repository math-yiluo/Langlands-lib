# Highest weight of the Harris contragredient coefficient

The contragredient of the complexified algebraic coefficient acts by
negative transpose on its linear dual. The action
`harrisCoefficientDualLie` agrees with the action in
`HasDualInfinitesimalCharacter`, so the equality of scalars on the centre
of the universal enveloping algebra can be written using this action.

The Harris complex Lie chart has a scalar coordinate and one matrix
coordinate for each real place. `harrisCoefficientDualMatrixLie` sets the
scalar coordinate to zero and pulls the matrix coordinates back through
the inverse chart. Evaluation of the restricted action on a functional
then gives the negative of that functional evaluated after the original
coefficient action.

Irreducibility gives nontriviality of the complexified coefficient.
Finite dimensionality passes to the complexification and its dual, and
the dual of this nontrivial vector space is nontrivial.
`Kostant.exists_productHighestWeight` thus gives a nonzero highest-weight
functional with nonnegative integral differences between earlier and
later diagonal coordinates in each factor. Adding the half-sum of the
upper triangular positive roots makes the real parts strictly decreasing
in each factor by `Kostant.productHighestWeight_shift_strictAnti`.
