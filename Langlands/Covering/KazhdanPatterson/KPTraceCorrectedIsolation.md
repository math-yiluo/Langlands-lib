# Isolating a Satake system after changes of level

`CorrectedPlaces.traceIndex` indexes genuine discrete summands of a given
orthogonal decomposition with a common nonzero vector fixed at every
outside place, using the modified adelic embeddings. The index depends on
the corrections and the decomposition and is independent of the test
operators.

`CorrectedPlaces.wordIsolation` derives the compression sum for one
ordinary Satake system and the prescribed central character. The ordinary
operator has spherical image outside the selected places and trace-class
cuspidal compression. The cover operator is trace class with discrete,
genuine image in the central eigenspace and is fixed at the modified
levels. Assume the word trace identities with the same multiplier for all
words, using the given ordinary weights. The sum uses that multiplier on
each discrete compression and has value the ordinary weight at the chosen
index.

This is the argument of `tameWordIsolation` and `tensorCentralIsolation`
for the modified embeddings in the spectral comparison of Flicker and
Kazhdan (1986), §§19–20. `CorrectedPlaces.wordTrace` bounds the Hecke
scalars and expands every cover word trace. A nonzero compression weight
forces membership in `traceIndex` by `kpDiscreteTraceWeight_support` and
`kpDiscreteTraceWeight_fixed`. Restricting to this subtype therefore
preserves the sum. The ordinary word expansion and the assumed trace
identities give `kpTraceWordComparison`. Its fibre theorem selects the
ordinary Satake system. Finally `kpDiscreteTraceWeight_hasSum_central`
restricts this fibre to summands in the specified central eigenspace.
