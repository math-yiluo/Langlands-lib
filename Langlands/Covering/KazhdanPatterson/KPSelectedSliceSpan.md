# Local restrictions of a selected slice span

`kpSelectedSliceSpan_le` applies to a function on a restricted product cover
whose pullback along the cover map factors into a joint function at a finite
set of places and normalized one-place functions outside it. A submodule of
functions at a selected place contains the slice span if it contains the
local restrictions with base points represented by tuples that are the
identity at that place.

The proof pads the tuple defining a slice with identities outside the
selected set and replaces its coordinate at the slice place by one.
`localEmbedding_mul_coverMap_replaceAt` identifies local left multiplication
at this base point with inserting the varying coordinate. The outside
factors stay equal to one, so the resulting restriction is the slice.
`Submodule.span_le` extends the inclusion to the span.
