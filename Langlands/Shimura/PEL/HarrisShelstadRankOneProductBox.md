# Stabilizer and transverse factors of an exponential box

The rank-one stabilizer has a continuous group isomorphism to its image
in matrix units. Both topologies are induced by the matrix units, and
the isomorphism is the inclusion on underlying units.

`HarrisShelstadRankOneProductBoxStatement` concerns the base point
`(x, (ρ : ℂ))` with real `x` and real `ρ ≠ 0`, and a common radius `a > 0`.
For `ρ ≠ 0` the four adapted directions form a basis of the rank-one unitary
Lie algebra. The first two are the stabilizer basis, that is, the basis of
the Lie algebra of the stabilizer of the base point. The last two are the
transverse directions. The statement says that the image of the open
coordinate ball of radius `a` under the ordered exponential map in these four
directions is the product, in this order, of two images: the stabilizer
image of the two-dimensional ball of radius `a`, and the transverse
exponential image of the two-dimensional ball of radius `a`.

`harrisShelstadRankOneProductBox` proves it. Splitting the ordered product of
exponentials after the first two directions gives the stabilizer factor
followed by the transverse factor. The coordinate sup norm splits the
four-dimensional ball of radius `a` into two balls of the same radius.
