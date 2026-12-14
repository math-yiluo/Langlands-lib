# Kernel averages for local trace comparison

`RankTwoMatching.kernel_average` pushes an integrable function on a central extension down to the base by averaging over the finite coefficient group. The resulting function has the same integral for the pushforward measure. Left translation preserves both integrability and the integral. Reindexing by the coefficient of a lift gives the pointwise formula independently of that lift.

The proof of integrability adapts the null-set argument in `KPWeylIntegrationFormula`. A measurable representative upstairs can differ on a null set. Saturating that set by the countable kernel still gives a null set, and making the function zero on that saturation gives a measurable representative downstairs. This argument requires no measurable choice of section.

`average_covariant` reindexes the character-weighted average by right multiplication in the coefficient group. `average_product` identifies the average of a test times a genuine character at a lift with the character value times the weighted average of the test. These are the two finite-sum identities needed for the anti-genuine projection in `KPRankTwoMatching`.
