# Finite disintegration from absolute convergence of frame phases

`HasCompactOpenPhaseSums` asks for integrability and absolute summability of
the frame phase integrals when the test is a compactly supported real-place
Schwartz function times the indicator of a compact open finite set.

For a finite dimensional simple rational algebra with involution assume
that each nonzero symmetric element is a unit. Under `HasCompactOpenPhaseSums`
and `IsFrameProductNormalization`, the theorem
`IsFrameProductNormalization.exists_finite_disintegration` constructs finite-place
fiber measures for `finiteLevelTuple`. They are finite on compact sets and
satisfy `HasContinuousFiberDensity`, including concentration on the designated
level and disintegration against continuous complex weights.

The proof uses the coordinate homeomorphism of the finite algebra with a
finite power of the finite adeles to transfer total disconnectedness and the
topological hypotheses of `exists_fiber_density_of_compact_open`. For each
compact open source set, its finite level image is compact. By
`exists_separatedRowCutoff`, a single separated cutoff is one on that image
paired with a neighborhood of the real level of zero. Pull this neighborhood
back to the real triples and apply `exists_normalized_bump_along` to the
identity map to get a smooth test of integral one supported there.

Absolute phase summability for the product test now yields the quotient
density by `isFrameLevelDensity_of_summable`. The two product measure
identities allow `IsSeparatedRowCutoff.finite_density` to recover a finite
density for the original indicator. The compact open criterion finishes
the construction for all tests.
