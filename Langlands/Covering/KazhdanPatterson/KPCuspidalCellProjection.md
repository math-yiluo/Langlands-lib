# Simultaneous local projection for a cuspidal component

`KPTraceCoverData.HasCuspidalCellProjection` fixes a tame finite place, a
cuspidal realization and a Satake parameter. It asks for a tuple realizing
the parameter and the actual local component by a principal series, and
for a uniformizer of order one. The same tuple and uniformizer must work
for every finite set of ordinary competitors and every finite set of
genuine irreducible admissible competitors. The interpolation coefficients
may depend on both sets.

The two tests are the interpolated regular cell tests. The conclusion
`IsKPFiniteCellProjection` gives anti-genuineness on the cover and matching
of orbital integrals. On the ordinary set the trace detects the given
spherical parameter. On the genuine set the trace detects character lifts
to this linear principal series. The nonzero values are the volume of the
congruence subgroup downstairs and the volume of its lift times the size
of the kernel upstairs. These equalities hold for every choice of Haar
measures. The definition gives no bound on the size of the competitor sets.

`hasCuspidalCellProjection_of_transfer` proves this assertion outside the
exceptional set for rank greater than one under Mezo's first assumption,
bicontinuity of the completion isomorphism and character transfer for
ordered tame series pairs at this place. The last hypothesis is the
content of `KPTraceCoverData.TameSeriesTransfer` spelled out at the place.
The proof obtains the needed coprimality from the first assumption and
uses `exists_cuspidal_tameSeriesPair` to choose the tuple and a genuine
model. Transfer gives the character lift for that pair. Surjectivity of
the order gives the uniformizer, and `completion_topology_eq` converts
both continuity proofs to the field model. Applying
`exists_kpFiniteCellProjection` with the local Steinberg cocycle, the
normalized splitting and the diagonal formula gives the asserted tests.
