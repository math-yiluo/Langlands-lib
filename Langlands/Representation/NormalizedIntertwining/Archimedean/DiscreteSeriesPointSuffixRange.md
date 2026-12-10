# The suffix extraction range invariant

`DiscreteSeriesSuffixRangeStatement` assumes
`DiscreteSeriesEndpointPairIrreducibilityFor` over ℝ or ℂ. In a fine source
of irreducible admissible discrete series blocks with weakly decreasing
real exponents, the normalized extraction of any suffix and the normalized
reversal of that suffix from the opposite suffix order both have regular
values. Their images agree as sets of functions on the ambient group.

The proof uses the trivial extraction and the reversal of a length-zero
interval for the empty suffix. Both permutations are identities, so the
identity presentation gives the same regular value on both sides.
Decreasing induction on the first index of the suffix then applies
`discreteSeriesSuffixRangeStep` at each adjoining entry.

`discreteSeriesSuffixRange_of_maximalEnd` applies this result to the full
segment when its upper endpoint is maximal. The cut threshold is one above
that endpoint, so it leaves an empty prefix. Injectivity of the entry
positions gives the length \(k_i+1\), and the comparison reverses that many
initial positions.

The induction and empty-suffix case come from Mœglin and Waldspurger,
*Le spectre résiduel de GL(n)*, Annales scientifiques de l'École Normale
Supérieure 22 (1989), Lemma I.8(ii), printed pp. 636–638.
