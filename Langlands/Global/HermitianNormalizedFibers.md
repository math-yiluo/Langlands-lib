# Normalized Hermitian frame fibers

`IsNormalizedFrameFamily` packages the factors of `IsFrameProductNormalization` with a continuous disintegration of the finite additive Haar measure by the tuple of trace coordinates. The measures indexed by rational levels are the restrictions of this family to the finite images of those levels.

`finiteLevelTuple_eq_iff` recovers the finite Hermitian value from its tuple by the trace lift on symmetric elements. Consequently the measures at rational levels are concentrated on the corresponding fibers, and they inherit finiteness on compact sets.

For a finite dimensional simple division algebra over the rationals, an involution of the second kind and an invertible symmetric coefficient, `exists_normalizedFrameFamily` starts with arbitrary additive Haar measures on the two additive real chart factors. It uses `exists_frameProductNormalization` to choose compatible measures, then applies `exists_finite_disintegration` using `hasCompactOpenPhaseSums`. For every nonnegative constant mass, `IsNormalizedFrameFamily.kernelLimit` follows from the product normalization kernel limit by taking the integer span of a rational basis and applying `isFrameFourierBox` to that lattice.
