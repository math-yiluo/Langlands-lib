# The regular spherical fundamental lemma for unramified unitary similitudes

`unramifiedSimilitudeRegularFundamentalLemma` proves the
[uniform relative statement](UniformSimilitudeRegularFundamentalLemma.md).
Fix a characteristic-zero nonarchimedean local field `F` in `Type`, a positive
rank `n` and an unramified datum `D` at the specified universe levels.
We prove `RegularStableMatching D f φ` for every norm pair `(f, φ)` by
splitting on `IsField D.base.M`.

## Field case

Apply the [global comparison theorem](SimilitudeRegularFundamentalLemmaOfGlobalComparisonProof.md)
at `F`. This uses the comparison by sectors and recombination of the trace
identities. Its four inputs are supplied as follows.

1. The [global realization theorem](SimilitudeGlobalRealization.md) applies
   uniformly to the quadratic field and cyclic étale algebra in the realization
   problem.
2. The [global comparison inputs](SimilitudeGlobalComparisonInputsProof.md)
   are provided by `similitudeGlobalComparisonInputs`.
3. The [regular unit theorem](SimilitudeRegularUnitFundamentalLemmaProof.md)
   applies at each positive rank.
4. At every positive rank and for each datum with field coefficients, combine
   [elementary matching](SimilitudeRegularElementaryMatchingProof.md),
   [spherical trace replacement](SimilitudeSphericalTraceReplacementProof.md)
   and [the six descent inputs](SimilitudeRegularDescentInputsProof.md).

Specialize the resulting comparison to `n`, `D` and the field hypothesis.
It gives the required implication for all the test pairs at once.

## Split case

When `D.base.M` is not a field, `D.isSplit_iff_not_isField` gives `D.IsSplit`.
The first conjunct of the [split regular theorem](SimilitudeSplitRegularFundamentalLemmaProof.md)
is exactly the assertion for arbitrary norm pairs.
