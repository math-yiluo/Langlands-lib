# Naturality of the integral single-place Harris coefficient comparison

Fix a small tame level with hyperspecial level at \(p\), a place above \(p\)
and a coefficient place \(\lambda\) away from \(p\). Use the integral
representability, finite étale level maps and generic-fibre comparison data.
The comparison with `cmIntegralTraitCoefficientModel` uses `D.IsDivision`
and the supplied `IntegralDivisionProperStatement`.

`cmIntegralTraitTameLambdaSystem` uses the actual single-place tame covers
and their lattice quotient actions at each positive exponent. For an
irreducible \(\pi\) in the coefficient valuation ring,
`cmIntegralTraitTameLambdaSystemIso` identifies the \(\pi\)-power cokernels
of the projected chosen system with this associated sheaf diagram. Its
components are `cmIntegralTraitTameLambdaModelIso`.

On the full covers, the lattice quotient maps are equivariant for the
projected residual groups and commute with the adic reductions. Their
naturality is checked on tensors with coefficient one using
`cmHarrisTameLambdaReduction_transition`. The full coefficient model
comparison, scalar extension and lattice quotient therefore compose to
give a map of diagrams. The full-to-single-place cover maps identify the
two associated diagrams built from the single-place modules.
`cmIntegralTraitTameLambdaModelIso_projection` identifies the component
comparisons after precomposing with the uniformizer cokernel projection and
postcomposing with the cover comparison. Cancelling these two maps proves
the desired naturality.
