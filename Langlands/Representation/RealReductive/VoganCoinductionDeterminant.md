# Moving a determinant twist across a coinduction adjunction

Let `i` be a geometric pair map and `D` a finite-dimensional module of the
target pair. Suppose tangent curves start at the identity in both pairs,
the target group is topological and inversion of a tangent curve in the
target negates its tangent vector. `IsRightAdjointValue.detTwist` proves
that a coinduction counit still represents the right adjoint after twisting
the output by the determinant of `D` and the coefficient by the determinant
of the restriction of `D`.

For a test module `T`, `detUntwist` twists by the determinant of the finite
dual of `D`. The resulting scalar on the compact group is the determinant
at the inverse group element. The infinitesimal scalar is the negative
trace, by writing the negative transpose in a dual basis. Thus intertwining
from `T` to either twisted module is equivalent to intertwining from
`detUntwist` of `T` to the corresponding original module. The linear maps
are unchanged, so the original adjunction supplies existence and uniqueness.
This gives an internal way to move the determinant in standard induction
through an ordinary coinduction step.
