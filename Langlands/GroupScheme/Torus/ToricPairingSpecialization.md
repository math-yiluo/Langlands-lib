# Specializing multiplication comparisons on a self-product

The map on actual self-products induced by a base change is itself a base
change. Its projections identify the two unit axes and the two multiplication
maps through the corresponding commuting squares.

For a line bundle with a comparison between its two multiplication pullbacks,
fix a torsion parameter and restrict the comparison to its slice. The frame on
the parameter-unit axis gives a frame on the multiplication pullback of the
slice. Evaluating it at the unit and at a torsion point gives the same scalar
as evaluating the comparison on the square and using the axis frame on its
two target fibres. This identifies the fibre comparison with the point
comparison that occurs in the Cartier character.

`pairingAut_square` transports the scalar comparison through a map of products.
The source composition isomorphisms cancel in the fibre comparison, and the
target composition isomorphisms cancel against the restricted frames.
`pairingAut_sectionAlong` identifies restriction of the two sections with
pullback of the structure-module automorphism.
