# Degree-zero cohomology and square-integrable Harris summands

The degree-zero case of the Harris summand calculation follows from
irreducibility and square integrability. This gives a direct proof of
vanishing in degree zero in the setting of Borel–Wallach, Chapter II,
Theorem 5.3, as applied to the Harris similitude group by Kottwitz (1992,
p. 659).

`finiteDimensional_of_tensorCocycle_ne_zero` evaluates a degree-zero
cocycle on the unique empty tuple. Its value is fixed by the compact
action and killed by the tensor Lie action, by the degree-zero
Chevalley–Eilenberg formula. Contraction of this tensor maps the
finite-dimensional coefficient dual to the first factor. The diagonal
compact action and the tensor Lie action formulas show that the image is
stable under both actions. A nonzero cocycle has nonzero image, so
irreducibility makes the contraction surjective.

`harrisUnitaryDistinguishedProjection` is the continuous surjection to
the distinguished factor. The orbit map of that factor onto the
negative-line ball is surjective by `harrisBallSection_smul_origin`.
The ball is a nonempty proper open subset of its connected Hausdorff
affine space, so it cannot be compact. `noncompactSpace_harrisMultiplierOne`
transfers this noncompactness through the real matrix chart.
If the summand were finite-dimensional, its image in the Hilbert space
would be closed, so every vector in its Hilbert closure would come from
the summand. Parseval's identity on this finite-dimensional Hilbert
space expresses the squared norm of the translate of a nonzero vector
as a finite sum of squared matrix coefficients. Those terms are
integrable by the square-integrability assumption. Unitarity makes the
squared norm a nonzero constant, which contradicts the infinite Haar
mass of the noncompact multiplier-one group.

`finrank_harrisPacketSummandCohomology_zero` combines these arguments to
give the degree-zero dimension in the actual archimedean pair.
