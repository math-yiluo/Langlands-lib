# Similitude points from the orbit coordinates

`OrbitCoordinates.hom` takes points of the product of restricted groups to the original similitude group. First `factors` evaluates the product in tensor matrix coordinates. The matrix embedding respects adjoints because the entry at row $a$, column $b$ of the adjoint is the conjugate of the partner entry at the reversed column and reversed row. The compatibility of the coefficient identifications with partner conjugation therefore supplies the remaining hypothesis of `AlgebraInvolution.assemble`.

The resulting homomorphism is injective. Its image is determined by the support of the underlying matrix by `mem_range_assemble` and the range computation of `OrbitMatrixEmbedding`. In particular, when the shapes agree with a standard Levi the image is that Levi.

The entry and multiplier formulas give the torus, Borel and radical tests in the original group. The tests pull back zeros below or off the diagonal and ones on the diagonal along field identifications. For positive rank the multiplier of a radical element is one, so injectivity of the scalar identification gives multiplier one in every factor as required for the restricted radical.
