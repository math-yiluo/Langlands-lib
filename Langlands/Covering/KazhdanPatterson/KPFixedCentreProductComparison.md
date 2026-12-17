# Operator comparison for full test products

`KPTraceCoverData.HasEllipticMatchingFactors` augments `HasMatchingFactors` by requiring one place in the distinguished finite set at which both factors have regular elliptic support. On the cover this means regular ellipticity of the projected matrix wherever the factor is nonzero. The final argument selects pointwise matching at infinity by default or orbital matching via `.orbital`.

## From local support to traces

`IsCoverProduct.support` lifts a point in the nonzero set of the global function to the restricted product. Choose a finite set large enough for the product formula, for integrality outside the set, and to include the specified place. Nonvanishing of the product gives nonvanishing of that local factor. By `kpSplitCentreQuotientProjection_eval_finite` its underlying matrix is exactly the projection of the original point at this place. Thus the local elliptic hypothesis passes to compact representatives supported inside the full average, as stated in `IsCoverProduct.ellipticAt`.

`HasEllipticMatchingFactors.compare` assumes continuous factors, compact representatives supported inside the respective full averages, anti-genuineness of the covered representative and a trace-class realization of each cut. It uses the pushforward of the covered Haar measure on the linear group. The linear support argument uses `IsLinearProduct.support`. On both sides `kpTraceEllipticAt.cut` and `kpTraceEllipticAt.rational` give regular elliptic rational support. Applying `kpTraceCentralTrace.expansion` uses compactness of the rational centralizer quotients and closedness of the corresponding orbits. The resulting finite geometric expansions have equal values by `compare_of_test_products_of_orbital_matching` after applying `MatchesAtInfinity.orbital`.

## Outside Hecke words

For rank at least two, assume spherical orbital transfer and the tame unit conditions outside the exceptional set, which contains every distinguished place. `HasEllipticMatchingFactors.word` applies `HasMatchingFactors.word` and uses the finite replacement formula to see that the distinguished elliptic factors are unchanged.

`HasEllipticMatchingFactors.outsideWordTraces` combines this with `HasKPLinearWordTraces` for the linear factors and one trace-class realized cut for the covered factors. The factors are restricted tests, and the covering character is continuous, genuine and trivial on the automorphic subgroup, with the prescribed restriction to the split quotient. For each word, `exists_coverWordTest` gives the covered test and its sector trace on the nonzero finite invariant automorphic measure. The comparison gives precisely this trace as the linear moment, so the scalar in `HasOutsideWordTraces` is one. The finite set in that identity consists of the places occurring in the word, and the replacement at each such place uses the ordered subword there.
