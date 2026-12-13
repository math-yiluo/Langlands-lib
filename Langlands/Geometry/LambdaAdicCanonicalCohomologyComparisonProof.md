# Cohomology comparison for canonical pullbacks

The proof of `canonicalCohomologyComparison` combines `integralPushforwardComparisonStatement` with
`rationalPushforwardComparisonStatement` using `properLambdaAdicComparisonReduction`.
The resulting comparison with pushforward cohomology and
`properPushforwardComparisonStatement` give compatibility with proper pullbacks by
`cohomologyPullbackReduction`. Finally `cohomologyComparisonTraceReduction` uses the
identity `proEtaleTorsorTracePullback` to obtain compatibility with trace. After pullback to the total
space both sides agree by the deck transformation formula and pullback compatibility.
The pullback is a monomorphism, so this suffices.
