# Unitary restriction of a similitude archimedean factor

`CentralSimpleUnitaryData.unitaryArchimedeanPairInclusion` includes the
unitary Harish-Chandra pair in the actual archimedean pair using the matrix
charts. It composes the comparison of the two presentations of the unitary
compact with the inclusion of the norm-one pair. On Lie algebras the inclusion
sets the multiplier coordinate to zero.

`isGKModule_unitaryRestriction` transports the Harish-Chandra module axioms
along this inclusion. Compact orbit spans lie in the original orbit spans,
and continuity follows from the real group chart. The real Lie chart carries
the derivative of each unitary tangent curve into the actual Lie algebra.
The adjoint identity follows from equivariance of the pair inclusion.

`AutomorphicTensorFactors.positiveRealScalar_trivial` assumes a joint
automorphic realization in the canonical quotient for division data.
Tensoring with a fixed nonzero finite vector and applying the realization
gives an injective map of the archimedean factor into automorphic forms.
Positive real scalar translations fix the canonical representatives.
Evaluation along the one-parameter subgroup of positive scalars is
therefore constant, so differentiation gives zero for the Lie generator.
The two action identities follow by injectivity.

For positive rank, `AutomorphicTensorFactors.unitaryRestriction_irreducible`
uses the positive scalar factorization of elements of the actual compact
and the decomposition of a complex Lie element into its unitary projection
and scalar component. The action identities imply that a submodule stable
under the unitary pair is stable under the original pair. Irreducibility of
the original factor then gives irreducibility on restriction.

The construction uses the pair comparison in
`HarrisTaylorCMUnitaryPairCohomology`, the compact and Lie decompositions
in `SimilitudeNormOneRelativeCohomology`, and the equivariant tensor
realization of `SimilitudeAutomorphicTensorFactors`.
