# The norm-one pair of the Harris similitude group

`HarrisUnitaryGroup` is the group of actual unitaries in the Harris matrix model. The
existing `AlgebraInvolution.unitaryEquivKernel` identifies it with the kernel of the
similitude multiplier. Pulling `harrisKInfinity` back along `unitaryInclusion` gives
`harrisUnitaryCompact`, denoted by \(K_c\). The quotient by this subgroup is
`HarrisUnitaryDomain`.

The complexified Lie algebra `HarrisUnitaryLieAlgebra` embeds in `HarrisLieAlgebra` by
\(X\mapsto(0,X)\). The compact Lie subalgebra is the inverse image of `harrisKAlgebra`.
The adjoint action is matrix conjugation and intertwines the similitude adjoint action
under this embedding. `harrisUnitaryStabilizerPair` combines these objects with the norm-one real
form and the entrywise derivative relation `IsHarrisUnitaryTangent`.

This is the restriction to multiplier one of the model in
`Langlands.Shimura.Unitary.HarrisArchimedeanPair`. Harris–Taylor, *The Geometry and
Cohomology of Some Simple Shimura Varieties*, §III.1, printed p. 92, identifies the
archimedean domain using the stabilizer of the defining homomorphism. The use of a
maximal compact subgroup of the multiplier-one group is the setting of Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*,
2nd ed., Chapter VII, §2, printed p. 139. The definition of the pair follows
Knapp–Vogan, *Cohomological Induction and Unitary Representations*, (1.64), using the
conjugation action and tangent data of the ambient pair.
