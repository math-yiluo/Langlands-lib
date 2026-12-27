# Identity component of the complex orthogonal matrix group

Let $J$ be a symmetric complex matrix with nonzero determinant on a finite index set. In the usual topology on matrices, `component_matrixIsometries` identifies the connected component of the identity in
\[
  \{A : A^t J A=J\}
\]
with `properMatrices J`, the subset with determinant one. The transpose here is the ordinary transpose, with no complex conjugation.

This is the matrix version of `Langlands.QuadraticForm.complexOrthogonalConnected`. For the quadratic form $Q(x)=x^tJx$ the polar form is twice the bilinear form with matrix $J$, so it is nondegenerate. Polarization and `Matrix.toBilin'_comp` identify preservation of $Q$ with the matrix equation. Taking determinants in that equation shows $A$ is invertible. This gives a quadratic isometry with linear map `A.toLin'`.

The map sending a matrix to its action on vectors is continuous for the pointwise topology. It carries the identity component into the identity component of the quadratic isometries. In the other direction `columns` evaluates a function on the coordinate vectors to obtain the columns of a matrix. This map is continuous and recovers every matrix from its action. The lemma `columns_image` uses equality of the linear and matrix determinants to identify the image of `properActions Q` with `properMatrices J`. This gives one inclusion of the component formula by recovering each matrix, and the reverse inclusion by preconnectedness of that image and membership of the identity.
