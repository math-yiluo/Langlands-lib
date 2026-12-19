# Proof of the hyperspecial volume formula

`congruenceProduct` first uses formal smoothness and adic completeness to
lift every point of each residue group. In an integral fiber of the product
it lifts the distinguished residue point by the same argument. Two lifts
of this point agree by formal unramifiedness and the vanishing of the
intersection of the powers of the ideal. The coordinate identifications
therefore give a bijection on the first congruence subgroups.

For an open embedding of a compact group, pull Haar measure back to the
compact group. The index of an open subgroup times the mass of its image
equals the mass of the full image. Applied to each reduction kernel, the
index is the cardinality of the residue group by surjectivity. Now
`residueCount` gives equality of the ambient index and the product of
the two other indices. Since each full integral group has mass one, the
first congruence subgroups have matching product volumes. The index being
cancelled is nonzero, as its product with the kernel volume is one.

Finally restrict the homomorphism to the product of these two compact
subgroups. Its image is open and the continuous injection is an embedding
by compactness and the Hausdorff property. Apply the index formula twice
to the same smaller subgroup, once for this embedding and once for the
inclusion into the source with its product measure. The common finite
positive index cancels. The smaller image is open by the embedding and
compact because an open subgroup of a compact group is closed.
