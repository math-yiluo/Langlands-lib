# Matching the central averages of the adelic tests

`MatchedCentralAverages` combines the regularity and character conditions of
`RealizesTensor` with `kpTraceMatchedTests` for the averaged functions.

`RealizesTensor.averages` retains only the existence of the two factored
functions. `RealizesTensor.matched` uses this consequence in
`TameOutside.assemble`, then applies the full realization formula to the
assembled families. With tame unit transfer, matching at the selected
finite places and at infinity, and the exceptional orbital vanishing
condition, `TameOutside.matched` proves matching of the central averages of
the concrete tests. Continuity, compact support and the coefficient law in
this conclusion refer to the tests before central averaging.
