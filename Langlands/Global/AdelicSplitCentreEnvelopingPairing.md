# Full enveloping adjunction for positive-centre-invariant functions

`Langlands.Global.AdelicGroupPoints.splitCentreEnvelopingPairing` proves formal adjunction for the full ambient archimedean enveloping action on the actual norm-one quotient. The two finite-level smooth rational-invariant functions are invariant under the positive split centre. All products of paired operator translates are assumed integrable.

For each real Lie generator, `splitCentreTangentDecomposition` splits its tangent into a norm-one direction and the derivative of a smooth flow in the canonical positive split centre. Invariance makes the derivative along the central flow zero on each original function. The resulting generator is central in the enveloping algebra, so it also kills their operator translates. The generator in the pairing can therefore be replaced by its norm-one part. The directional integration-by-parts identity makes that part skew-adjoint. `normOneEnvelopingPairing_of_generators` then extends the identity to the full complex enveloping algebra and its formal adjoint.

This permits the use of the full enveloping centre in Delorme's norm-one orthogonality argument when the functions are invariant under the positive centre. [Delorme, *On the spectral theorem of Langlands*, §4, (4.6)](https://doi.org/10.1016/j.aim.2023.109107).
