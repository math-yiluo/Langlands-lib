# Trace comparison from global inputs

The theorem `similitudeStableBaseChangeTraceComparison_of_globalInputs`
proves `SimilitudeTraceComparisonOfGlobalInputs D`. Its named hypotheses are
`hTests : SimilitudeStableBaseChangeGlobalTests D`,
`hCount : SimilitudeAdelicNormFibreCount D`, and
`hGeom : SimilitudeStableBaseChangeGeometricComparison D`. The
positive-centre norm component follows from `similitudePositiveCentreNorm`
without these hypotheses.

The cutoff place gives regularity of each ordinary rational parameter at the
prescribed place by `isSimilitudeRegularAt_of_rational`. The prescribed
factorization expresses the ordinary and twisted values as a common outside
factor times the respective local sums, with an additional \(1/l\) on the
twisted side. `SimilitudeLocalTestsMatch.sum_eq` compares these sums using the
measures specified by the factorization. It gives the identity \(b=a/l\).

The global tests supply the two finite trace expansions. Their real chart can
be used by `SimilitudeArchimedeanMatch.changeChart`. The fibre-count hypothesis
supplies rational norm parameters, and the geometric comparison supplies the
weights and the factorization on their fibres.
`similitudeTracePairIdentity_of_fibreValues` then gives the trace ratio
\((l\gcd(2,n,l))^{-1}\).

This is the passage from the regular elliptic sums to the quotient trace
identity in Clozel, *The fundamental lemma for stable base change*, Duke
Math. J. **61** (1990), pp. 291 and 294, (6.20)–(6.23). The normalization and
fibre weights here are those of the similitude statements.
