# Agreement of the local-field Jacquet models

The bundled local-field presentation used for segments and the
unbundled field presentation used for the matrix Aubert operator
construct the same normalized Jacquet functor. The coinvariant quotient
and inverse half-modulus action agree definitionally.
`localFieldJacquetModels_eq` proves equality of the functors by `rfl`.
`localFieldJacquetClassModels_eq` gives the corresponding definitional
equality of their maps on the exact Grothendieck groups using the given
finite-length and short-exactness witnesses.

`matrixSegmentEndpointJacquetReversal` uses equality on objects to carry
the quasicuspidality and transported equivalence supplied by
`segmentEndpointJacquetReversal` to the matrix Jacquet functor.
[Endpoint Jacquet reversal](LocalFieldSegmentExchangeJacquet.md)
