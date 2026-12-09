# Proof of the discrete-series comparison

`isDiscreteSeries_map_normOneZeroGroupEquiv_iff` proves
`HarrisSimilitudeDiscreteSeriesStatement`. The proof uses the measurable equivalence
underlying `normOneZeroGroupEquiv`. Both actions at corresponding group elements are
the original Harris action, so applying the equivalence and its inverse identifies
the unitarity conditions.

The split-centre character gives equality of the finite parts by
`finitePart_harrisSimilitude_eq`. For two vectors in that common subspace,
`MeasurableEquiv.memLp_map_measure_iff` transports square integrability of their
matrix coefficient along the equivalence. Passing the two vectors between the
finite parts in each direction identifies the coefficient conditions.
