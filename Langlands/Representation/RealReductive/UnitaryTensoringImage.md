# Unitary globalization of an irreducible tensoring image

The equivalence of a unitary globalization gives the compact intertwining map
`IsUnitaryGlobalization.kIntertwiningMap`. It identifies the given compact action
with the canonical action on the Harish-Chandra vectors and the given real Lie
action with the exponential derivatives. Complex linearity gives the Lie
intertwining identity on the complexification.

`IsUnitaryGlobalization.isIrreducible` pulls a
\((\mathfrak g_{\mathbb C}, K)\)-submodule of the Harish-Chandra vectors back
along the equivalence. If the original module is irreducible, the canonical
module is irreducible, and the density and orthogonal projection argument in
`HilbertRepresentation.isIrreducible_of_harishChandra` applies.

`IsUnitaryGlobalization.isTensoringImage` precomposes the given embedding of the
algebraic tensoring image with the inverse of the globalization equivalence.
The map keeps the same range, the full generalized central eigenspace in the
tensor product, and intertwines both canonical actions.
`RealReductiveGroup.exists_unitaryHilbertTensoringImage` obtains the
globalization from admissibility and a positive invariant form, then applies
these two transfers to the resulting Hilbert representation.
