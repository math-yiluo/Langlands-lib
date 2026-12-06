# The complexified Harris Lie algebra in matrix coordinates

`harrisComplexLieEquiv` identifies the tangent algebra of the actual
complex similitude group with `HarrisLieAlgebra`. The chart sends a
tangent to its multiplier differential and the first matrix in each
ordered pair. The tangent equation determines the second matrix by the
multiplier differential minus the signature transpose of the first.
The bracket is the commutator on the first matrices and has zero
multiplier differential.

`scalarMatrixEquiv_changeCoefficients_real` identifies the first
matrix of a real algebra element after extending scalars to the complex
numbers. `scalarGroupSplitting_realPoint` applies this comparison to
a real similitude. Its first matrices are the real model's complex
matrices, and its multiplier is the original real multiplier included
in the complex units. These calculations realize
Kottwitz's real product (1992, p. 655) in the scalar extension used by the
algebraic coefficient representation.

For a dual-number tangent point `1 + εX`, the corresponding first matrix
at each place is `1 + εX_j`, by naturality of the matrix chart. The
multiplier is `1 + εc`, where `c` is the tangent multiplier. This compares
the group chart and its tangent chart over the same coefficient algebras.
