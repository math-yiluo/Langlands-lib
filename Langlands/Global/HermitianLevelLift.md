# Inverting the Hermitian trace coordinates

For the finite-dimensional simple rational algebra with involution, `traceLevelBasis` is the basis of symmetric elements dual to a chosen basis under the regular trace. `traceLevelLift` forms the linear combination of this dual basis after extension to any commutative rational algebra. Its image is symmetric, and computing the trace tuple term by term recovers the input coordinates.

The lift of the coordinates of a rational symmetric level is its scalar extension, by basis reconstruction. For an arbitrary element x of the extended algebra, reconstruction holds for the sum of x with its adjoint by tensor induction. For a pure tensor this follows from the rational assertion for the symmetric sum in the original algebra. Taking half a symmetric element gives reconstruction on the entire symmetric submodule.

`realLevelSkewEquiv` uses these inverse formulas to split the real algebra into trace coordinates of the symmetric sum and half the skew difference. Its forward map from the pair to the algebra takes half the lifted level plus the skew coordinate, as required by the hyperbolic chart.
