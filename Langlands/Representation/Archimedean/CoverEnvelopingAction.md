# Enveloping actions on a finite central cover

The Lie equivalence `RealReductiveGroup.coverLieEquiv` identifies the ambient
real reductive Lie algebra with the tangent Lie algebra of the cover.
`coverComplexLieEquiv` complexifies this equivalence, and
`coverEnvelopingEquiv` extends it to the complex universal enveloping algebras.

Conjugating a lifted exponential line gives the lifted exponential line with
velocity transformed by the ambient adjoint action. Differentiating at zero
gives `groupTangentConjugation_cover`. The universal property of the enveloping
algebra and the adjoint formula on pure tensors then give
`coverEnvelopingEquiv_adjoint`. For an inner-type base,
`adjointEnveloping_cover_center` follows from `innerTypeEnvelopingCenter`.

For a smooth vector, `hasDerivAt_coverExp_orbit` computes the derivative of
its orbit along a lifted exponential line. At zero this is the chain rule
with the velocity from `hasMFDerivAt_coverExp_smul`. The one-parameter
subgroup law transports the derivative to every time.
