# Concatenating ordered segment data

Several segment products, one for each block of an outer Levi, give a single
ordered `SegmentProductDatum` by concatenation. `concatenate` uses
`finSigmaFinEquiv` to keep each segment occurrence and its actual block.
`concatenate_segments` expresses the resulting list as the flattening of the
inner lists, and `concatenate_hasSegmentSocles` transports the supplied socle
witnesses along the same bijection.

For `nonempty_concatenate_induced_iso`, the inner shapes refine the outer
shape. The ordered refinement bijection matches coordinates in each block
with those of the flattened shape. `Parabolic.orderedProductRegrouping`
applies normalized induction in stages to identify the resulting
representation with induction of the inner products. This gives the
regrouping used in Zelevinsky's §6.7 from the transitivity of induction in
§1.1(c).
