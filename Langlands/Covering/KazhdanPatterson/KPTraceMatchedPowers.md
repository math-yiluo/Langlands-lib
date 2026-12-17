# Matched powers at infinity and finite tests

`KPTraceCoverData.MatchedPowers` combines the hypotheses on powers from
`KPTraceLinearPowers` and `CoverPowers` with the infinite-place clauses of
`CorrectedPlaces.Selected`. This is an internal sufficient condition for
using the same infinite operators throughout the finite-place comparison.
For each odd index the ordinary local factors must give the chosen smooth
compact kernel under `RealizesKPSourceKernel`. Both sides must give local
tests, satisfy the respective smoothness and convolution conditions, and
match **after** the prescribed central averages. The power conditions concern
the unaveraged operators. Existence of such families is a separate hypothesis.

`MatchedPowers.fill` applies `SelectedScales.fillCorrected` to any elliptically
supported family of comparison pairs. The hypotheses fix the finite scales,
the two distinguished places and the outside corrections. `replaceFinite_of_mem`
identifies the selected factors with the scaled ordinary functions and the
transported covering tests. Both background functions and the replacement
operation preserve the infinite coordinates by definition. This gives the
original linear kernel and agreement with the covering family at each
infinite place, irrespective of the finite pair or odd index.
