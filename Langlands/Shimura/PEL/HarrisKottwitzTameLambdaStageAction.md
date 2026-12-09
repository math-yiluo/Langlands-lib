# The uniformizer quotient with tame residual action

At each exponent, the tame level for the full Harris torsion module is contained
in the tame level for reduction at the coefficient place \(\lambda\).
`cmHarrisTameLambdaResidualMap` sends the full residual quotient to the
single-place congruence quotient by retaining each tame representative.
`cmHarrisTameFullResidualEquiv` identifies the full tame quotient with the
residual group of the full coefficient diagram via insertion of the identity
at the hyperspecial factor. At exponent \(r+1\),
`cmHarrisTameLambdaStageAction_succ` identifies the restricted single-place
action with the restriction of the point-count coefficient action at index \(r\).

Let \(\pi\) be an irreducible element of \(O_\lambda\). The morphism
`cmHarrisTameLambdaStageQuotient` composes the cokernel projection for \(\pi^k\)
on the scalar-extended module with the identification of that cokernel with
the single-place quotient.
Its formula on \(1\otimes x\) is `cmHarrisTameLambdaReduction` applied to \(x\).
For equivariance the proof reduces a residual group element to a tame
representative and checks the equality on tensors with coefficient one.
`cmHarrisTameLambdaReduction_action` gives the equality on those generators.

For a finite geometric étale torsor under the full tame residual group,
`cmHarrisTameLambdaStageAssociatedIso` identifies the cokernel of \(\pi^k\)
on the scalar extension of the full associated sheaf with the associated
sheaf of the restricted single-place action. This applies
`etaleAssociatedScalarCokernelIso` to the equivariant projection and the
module isomorphism `cmHarrisTameLambdaUniformizerStageIso`. The projection
formula is the scalar extension comparison followed by the associated map
of `cmHarrisTameLambdaStageQuotient`.
