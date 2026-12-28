# Comparing period evaluations after restriction

The auxiliary Weyl group used to calculate inversion factors can enlarge the action on the tori. The comparison of the original normalizer words takes place on the reference group. This is a derived step towards the normalization in Mœglin–Waldspurger I.6.3 (13), p. 164.

`AbsoluteTorus.restrictTo` retains the two lattices, twist and differential when pulling back an action. Covers and simple weight characters pull back too. `PeriodChart.restrictTo` uses agreement of the two coefficient actions to pull back the logarithmic cup product. The exponential and both evaluations on periods retain their coordinate identities by definition.

`WordPair.RootComparison` takes two charts for the same scalar period character. It requires a group map preserving the coefficient action and the degree two invariant, a `PeriodChart.Alignment` after restriction, and transport of the geometric and dual normalizer frames in opposite directions. `comparison` uses the adjointness proved from the alignment to compare the original pairs. Thus `scalar_eq` follows from the change of group and coboundary computations in `ReferencePairTransport`. The hypotheses concern the original words and tori. The existence of the transports for particular diagrams is separate.
