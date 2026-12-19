# The kernel of the adjoint representation

`IntegralExponential.kernel_eq_center` identifies the kernel of the algebraic
adjoint representation with the center, as subgroup functors, for a smooth
connected affine group over a field of characteristic zero. This supplies
the kernel hypothesis needed to transfer boundedness from adjoint matrices
to the adjoint quotient.

On affine tests a central point fixes every dual-number tangent by
conjugation. The coordinate formula for the adjoint representation therefore
identifies its matrix with the identity. An affine open cover gives the
same conclusion on arbitrary tests.

For the other inclusion, let the kernel act on the group by conjugation.
Its fixed subgroup is closed and representable. The action on tangent
vectors is trivial over every algebra by the definition of the kernel.
The fixed subgroup therefore has the full tangent space by
`AutomorphicAction.tangentSubmodule_fixedSubgroup`. Cartier's theorem gives
smoothness of this affine subgroup in characteristic zero. The smooth
closed subgroup criterion in `Langlands.GroupScheme.Rational.ActionLieRigidity`
now shows that it equals the connected ambient group. Thus every kernel
point commutes with all group points after any base change.
