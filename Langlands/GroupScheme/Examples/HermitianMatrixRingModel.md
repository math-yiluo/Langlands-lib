# Smooth affine models of Hermitian special unitary matrices

This construction extends the Gram twist of `HermitianMatrixGroupScheme` to a commutative
base ring and a finite projective coefficient algebra with an involutive algebra
automorphism. The scalar extension of the form is obtained by mapping the invertible Gram
matrix under the left inclusion into the tensor product. The tensor involution acts on
the coefficient factor and fixes the test factor.

The inverse-adjoint Gram twist is involutive because the Gram matrix and its inverse are
Hermitian. It commutes with the maps on tensor coefficients. `RingModel.groupScheme` is the
fixed closed subgroup of the resulting natural endomorphism of the Weil-restricted
special linear functor. The identity `gramTwist_eq_self_iff` identifies its affine points
with the determinant-one isometries of the scalar-extended Gram form.
`affinePointsEquiv_naturality` identifies coefficient change with entrywise application
of the tensor coefficient map.

For a nonempty matrix index type, `SpecialLinear.smooth_groupScheme` supplies smoothness
over the coefficient algebra. `AffineWeil.coordinateAlgebra_smooth` preserves it under
restriction of scalars. Over a noetherian base with two invertible,
`Corepresented.smooth_endomorphismFixedGroupScheme` then proves smoothness of the
fixed subgroup.
