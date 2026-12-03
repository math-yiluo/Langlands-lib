# The Lie quotient of the special fibre

The module implements the differentiation and reduction step of Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §13.3.4, pp. 470–471.
`moyPrasadSpecialFibreAction` pulls the integral conjugation action back to the
residue field. The finite Lie coordinates come from the Lie algebra of the
special fibre and its scalar extension to each test algebra.

For a homomorphism of groups with natural Lie coordinates,
`Lie.FiniteCoordinates.targetMatrix` writes the tangent map in those coordinates.
Naturality on the standard coordinate vectors identifies the matrix on each test
algebra with the scalar extension of its ground-field matrix. If the morphism
intertwines the group actions, evaluation on dual numbers gives equivariance of
the differentials. Hence the tangent matrices of the depth inclusions are
intertwiners on every affine test algebra.

`moyPrasadSpecialFibreDeeperLie` is the sum of the images of the tangent maps from
strictly larger depths. Stability of the images gives stability of their sum.
`moyPrasadSpecialFibreGradedQuotient` uses the quotient by this subspace to obtain
a representation of the depth-zero special fibre, with a split equivariant
projection to its finite coordinates.
