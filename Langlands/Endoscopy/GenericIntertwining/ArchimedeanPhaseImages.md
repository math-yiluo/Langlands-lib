# The phase coordinate of a pair of root subgroups

This is an internal compatibility argument for the split rank-one reduction of AGIKMS v3, Theorem 1.8.1 and §§2.1–2.3. `PhaseCoordinate.Images A B g` says the full norm-one map of `g` is induced by a homomorphism from the corresponding split rank-one group with upper and lower images `A` and `B` and an embedded upper parameter. The additive and measure scales of `g` are unconstrained by `Images` alone.

`PhaseChart.images` obtains the two images from the radical chart. `Images.crossing` transports them to the exponential subgroups for the two opposite rays. Conjugation by the Weyl matrix exchanges the images and inverts the diagonal parameter, giving `Images.turn`.

For two coordinates with the same images, `Images.compare` applies `OppositeImages.of_ranges`. Equality of the real dimensions excludes mixed fields. The real norm-one points are the identity and the negative unit, with the latter determined by the two images. In the complex case `OppositeImages.circle` supplies equality or inversion on the entire circle. The hypothesis `Over` fixes the additive parameter in the common field, and `SelfDual` fixes the positive measure scale. This gives equality of the two phase coordinates up to inversion of the norm-one parameter.
