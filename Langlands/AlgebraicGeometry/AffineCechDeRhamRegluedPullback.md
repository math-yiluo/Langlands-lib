# Corrected pullback of the marking in affine coordinates

For `regluingData` constructed from a finite differential frame and
`HodgeSummandCocycles` over a square-zero quotient, the original charts
map to the reglued scheme by the embeddings of its pieces. They are
local lifts of the marking followed by the projection from the
quotient. `regluedLocalPullbacks` uses their actual section maps in the
local pullback system. If the reduced scheme is proper over the
quotient base, `regluedMarking_pullbackH1` computes the corrected
degree-one map for the marking using this system.

For a tuple of charts, the gluing preimage formula identifies the
preimages of the other pieces in the chart at a chosen vertex.
The section map on the tuple intersection is bijective because the
restricted open immersion has that entire intersection as its image.
The overlap gluing relation identifies the section map at a second
vertex with the section map at the first followed by the coordinate
transition. This is `regluedLocalPullbacks_sections_transition`. The
calculation uses the global section map of the actual affine-open
endomorphism, expressed via the canonical affine spectrum comparison.
