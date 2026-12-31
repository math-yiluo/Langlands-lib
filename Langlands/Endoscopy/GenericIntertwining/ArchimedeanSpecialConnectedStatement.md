# The topology of the complex special orthogonal group

`SpecialConnectedStatement` asserts that the determinant-one isometry group
`ClassicalForm.special J` of an invertible symmetric complex matrix is connected
in its subgroup topology. The group is defined using transpose, so the form is
complex bilinear. There is no restriction on the dimension.

This is the subgroup version of `Langlands.QuadraticForm.component_matrixIsometries`
in `ComplexOrthogonalMatrices`. It allows the connected group criterion for inner
type to be applied directly to the special orthogonal realization, even when its
ambient group of isometries is disconnected.
