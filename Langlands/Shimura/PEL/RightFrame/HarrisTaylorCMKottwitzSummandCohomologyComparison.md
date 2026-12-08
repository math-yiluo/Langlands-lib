# Automorphic and compact-finite smooth cohomology of spectral summands

Fix a small CM level on the Harris tower and the character on the positive
real scalars induced by the inverse of the real central character. The
inclusion of fixed-level automorphic forms into smooth functions lands in
the compact-finite vectors. The quotient \(L^2\) realization intertwines
the compact action and is injective on the smooth level, so compact
finiteness can be checked in that realization. The inclusion commutes
with the spectral projections because both projections induce the same
orthogonal projection on \(L^2\).

For division data, `cmHarrisAutomorphicToSmoothLevelFiniteCohomology_bijective`
combines the automorphic-to-smooth comparison with the compact-finite
inclusion isomorphism. It uses the character space in the complexified
algebraic coefficient as the second tensor factor.

`cmHarrisAutomorphicToSmoothSpectralSummandCohomology_bijective` passes
the bijection on relative cohomology to each corresponding pair of
summands. Tensoring with a fixed coefficient preserves the commuting
inclusion and projection squares. After taking cohomology, the inclusion
square gives injectivity on each summand, and the projection square
carries a preimage on the whole level to a preimage in the summand.
