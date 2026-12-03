# The norm-one pair of the Harris similitude group

`HarrisUnitaryGroup` is the group of actual unitaries in the Harris matrix model. The
existing `AlgebraInvolution.unitaryEquivKernel` identifies it with the kernel of the
similitude multiplier. Pulling `harrisKInfinity` back along `unitaryInclusion` gives
`harrisUnitaryCompact`, denoted by \(K_c\). The quotient by this subgroup is
`HarrisUnitaryDomain`.

`HarrisUnitaryLieAlgebra` embeds in `HarrisLieAlgebra` by \(X\mapsto(0,X)\).
The compact Lie subalgebra is the inverse image of `harrisKAlgebra`. The adjoint action
is matrix conjugation and intertwines the similitude adjoint action under this embedding.
`harrisUnitaryStabilizerPair` combines these objects with the norm-one real form and
the entrywise derivative relation `IsHarrisUnitaryTangent`.

The algebraic definitions work for arbitrary index sets \(I\). In the Harris CM
application \(I\) is the finite set of real embeddings. For finite \(I\), the Lie
algebra in the pair is the complexification of the real norm-one Lie algebra.
The compact subgroup is \(U(n-1)\times U(1)\) at the distinguished place of a
Harris signature and \(U(n)\) at the other places. Its quotient is the positive
symmetric space.

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
§III.1, printed p. 92, identifies the archimedean domain using the stabilizer of
the defining homomorphism. For the finite matrix product, the maximal compact
subgroup of the multiplier-one group is the one used in the setting of
Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations
of Reductive Groups*, 2nd ed., §VII.2, printed p. 139. In that finite-dimensional
Lie-group setting the pair uses the conjugation and tangent conventions of
Knapp–Vogan, *Cohomological Induction and Unitary Representations*, (1.64).
