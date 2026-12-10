# Haar factors of a finite centralizer measure

`FiniteCentralizerHaarFactorsStatement` asserts that the local and away
measures of a `FiniteCentralizerHaar` are each left Haar and sigma-finite.

`FiniteCentralizerHaar.haarFactors` transports the finite adelic Haar through
`localSplit`. The inverse pushforward in `splitFiniteAmbientMeasure` cancels,
leaving the product of the given factors. `haarProductFactors` then gives
left Haar invariance, compact finiteness, and open positivity for each factor.
The factors inherit second countability by embedding into the finite adelic
group, and local compactness by projecting from its product coordinates.
Second countability and local finiteness give sigma-finiteness.
