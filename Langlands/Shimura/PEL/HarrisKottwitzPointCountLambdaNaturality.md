# Naturality of the point-count coefficient comparison

Use the integral representability, finite étale level maps and generic-fibre
comparison data for a small tame level with hyperspecial level at \(p\).
In the division case with the supplied integral properness statement,
`cmHarrisPointCountLambdaSystemIso` pulls the positive uniformizer quotients
of `cmIntegralTraitCoefficientModel` from the conjugate trait model to the
point-count trait model. It identifies the result with the point-count
coefficient diagram for the chosen coefficient place away from \(p\).

The proof first applies inverse image to
`cmIntegralTraitTameLambdaSystemIso`. At the positive indices, the
point-count covers are the base changes of the single-place covers on the
conjugate model, and the coefficient modules retain their lattice-reduction
maps. `etaleAssociatedVaryingSystemInverseImage` therefore gives the
comparison for the entire diagram. Its components combine the single-place
stage isomorphisms with the base-change isomorphisms on associated sheaves,
as in `cmHarrisPointCountLambdaModelIso`.
