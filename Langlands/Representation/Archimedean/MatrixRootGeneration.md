# Elementary generation of matrix groups and trace-zero Lie algebras

In the general linear group of rank at least two over an algebraically
closed field, a root of the determinant gives a scalar matrix with the
same determinant.
After dividing by it, Mathlib's transvection and diagonal induction for
the determinant-one group applies. The two-entry determinant-one
matrices are products of opposite root elements, using `rootDiagonal`.

For the complex trace-zero Lie algebra, the bracket of opposite root
vectors is a diagonal difference. `SpecialLinearWeights.decomp` expands
each trace-zero matrix in off-diagonal matrix units and diagonal
differences. Thus any Lie subalgebra containing all root vectors
contains every trace-zero matrix.
