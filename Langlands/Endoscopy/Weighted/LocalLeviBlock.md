# Local Lie integrals and splitting over a rational Levi interval

This construction applies the determinant formula of Halleck-Dubé,
Lemma 16.14, equation (16.2.2), to an arrangement of rational roots.
`InvariantCut.hasRows` represents each face of the top arrangement by
an invariant integral direction. The relative roots vanishing on that
direction are the relative roots of the corresponding Levi, by the
pairing formula for `relativeRoot`. The equality of the face spaces
identifies the Levi index by injectivity of `fixedSpaces`.

`LocalLieFamily.leviBlock` uses an integral local model, `LeviDirections`
and an invariant frame. The parameter is regular and the complex class
coefficients are arbitrary. The construction combines admissibility of
the local heights with parabolic descent to the normalized Levi sums.
`leviBlock_value_top` recovers the original weighted Lie class sum.

For two blocks on this common arrangement, `InvariantCut.blockValues`
records the separate values on the two nonempty disjoint parts and the
integrals of their measured product on the union. `PlacePartition.assemble`
extends these three values by zero on other sets. The partition labels
the two supplied blocks. Their interpretation as local integrals at the
specified places comes from the choice of blocks.

`InvariantCut.block_splits` proves `SplitsOn` for these values at every
index. It applies `LeviBlock.product_value` with `hasRows` and uses
`d_fixedSpaces` to write the determinants in the original Euclidean
space. The two class spaces and the two families of measured orbits may
lie in different universes.
