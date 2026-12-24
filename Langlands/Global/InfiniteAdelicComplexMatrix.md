# Differentials at complexified infinite places

`complexifiedPlaceEvaluation` evaluates an infinite adele in the lifted
complex field with the number-field algebra structure induced by the place.
`complexifiedPlaceRepresentation` extends a matrix representation over the
number field to the resulting base change of the group.

`kernelDifferential_complexifiedTangentCoordinates` compares two matrices
attached to a real tangent vector at the identity. One differentiates the
extended representation on the corresponding component of the complexified
vector. The other evaluates the adelic tangent matrix entry by entry. The
two matrices agree after removing the universe lift.

This comparison is derived from the tensor description of the coordinates
in `InfiniteAdelicComplexTangentCoordinates`. Tensor induction and
`complexifiedAdeleTensorCoordinates_tmul` identify the coordinate of
`1 ⊗ x` with the map on tensors induced by evaluation on coefficients.
Naturality of `Lie.kernelScalarExtension` then identifies the corresponding
Lie kernel element over the original group. Finally,
`MatrixRepresentation.tangentMatrix_baseChange` compares the group schemes
and `MatrixRepresentation.tangentMatrix_naturality` evaluates the matrix.
