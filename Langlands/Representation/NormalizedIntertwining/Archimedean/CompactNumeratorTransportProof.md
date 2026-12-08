# Proof for transported meromorphic numerators

The module proves `CompactNumeratorTransportStatement` as the theorem
`compactNumeratorTransport`. Fix a meromorphic family `P`, exponents `s` and
`s'`, and a K-finite input section `f`. Assume that every target block `π' i`
is admissible as a (𝔤, K)-module. The statement requires this hypothesis for
both conclusions.

Compact restriction is injective on the fixed target space of sections. Choose
an algebraic linear left inverse on the compact chart. The lemma
`MeromorphicFamily.compactRestriction_transportedNumerator` shows that the
compact restriction of each transported numerator section equals the original
numerator chart of the input restriction. Applying the left inverse recovers
the transported section from that chart.

Because the target blocks are admissible, the chart interpolation formula
`MeromorphicFamily.exists_chartNumerator_expansion` applies to `f`. It expresses
the numerator chart of the restriction of `f` using finitely many fixed charts
with entire scalar coefficients. Their images under the left inverse span a
finite-dimensional subspace that contains every transported section on `f`.
Applying an algebraic linear functional and substituting an entire parameter
curve gives a finite sum of entire scalar functions, which is analytic at every
point.
