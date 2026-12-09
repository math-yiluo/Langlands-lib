# The uniformizer stages of the integral Harris coefficient model

The uniformizer system at \(\lambda\) uses the exponent \(k+1\) at index \(k\).
In `cmIntegralTraitTameLambdaModelIso`, scalar extension of
`cmIntegralTraitTameCoefficientModelIso` commutes with the scalar maps defining
the uniformizer cokernels. The induced cokernel isomorphism followed by
`cmIntegralTraitTameLambdaStageSheafIso` gives the associated sheaf of the
integral single-place cover at \(k+1\).

The cokernel isomorphism commutes with the two quotient projections.
Composing the projection with the sheaf comparison and evaluating it on
the full tame cover gives the equivariant lattice projection, as recorded
by `cmIntegralTraitTameLambdaModelIso_projection`.

The point-count construction pulls the single-place cover back along the
inverse of `cmConjugatePlaceModelIso`. Associated sheaves of finite geometric
torsors commute with this inverse image. Consequently
`cmHarrisPointCountLambdaModelIso` identifies each resulting point-count
coefficient stage with the pullback of the corresponding uniformizer stage.
