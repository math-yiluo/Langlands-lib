# The single-place comparison of Harris coefficient covers

Let \(U\) be a small tame level and let \(k\) be a coefficient exponent. The
full coefficient level at \(k\) refines the single-place coefficient level for
\(\lambda\mid\ell\). The corresponding forgetful map on the integral trait
models commutes with the inverse deck arrows for elements of \(U\). Thus
`cmIntegralTraitTameLambdaStageCoverMap` is equivariant for the projection
`cmHarrisTameLambdaResidualMap` between the residual tame quotients.

Both covers are finite geometric torsors over the same base. Applying
`etaleAssociatedCoverComparison` to the equivariant forgetful map gives
`cmIntegralTraitTameLambdaStageCrossCoverIso`. Its forward map views the
single-place module on the full cover, with the action restricted along the
residual quotient map.

For an irreducible element \(\pi\) of the coefficient DVR at \(\lambda\),
`cmIntegralTraitTameLambdaStageSheafIso` identifies the cokernel of
multiplication by \(\pi^k\) on the scalar-extended full coefficient sheaf
with the associated sheaf of the integral single-place cover at \(k\).
The isomorphism composes `cmHarrisTameLambdaStageAssociatedIso` on the full
cover with the inverse of the cover comparison. Composing with the forward
cover comparison cancels this inverse, and
`cmIntegralTraitTameLambdaStageSheafIso_projection` identifies the resulting map out
of the scalar-extended sheaf with the scalar-extension comparison followed
by the equivariant lattice projection.
