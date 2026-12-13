# Tempered classification for the Kazhdan–Patterson covers

`Langlands.KazhdanPatterson.kpTemperedClassification` proves
`KPTemperedClassificationStatement`, Proposition 3.17 of Zou,
*Local metaplectic correspondence and applications* (2023).

The proof applies `kpTemperedClassification_of_squareIntegrableData` from
`KPTemperedClassificationReduction` to three results.

1. `kpEssentiallySquareIntegrableSegmentHead` realizes each square-integrable
   factor as the head of a segment, since the trivial twist gives essential
   square-integrability. Unitarity of the central characters forces the
   segments to be pairwise weakly unlinked. Their product is therefore
   irreducible.
2. `kpSquareIntegrableProductTempered` supplies temperedness modulo the centre
   of the induced product for every quotient Haar measure. This completes
   the first clause.
3. `kpTemperedSquareIntegrableSummand` exhibits any genuine irreducible
   tempered representation of positive rank as a direct summand of such a
   product. Since the product is irreducible, the inclusion is an isomorphism.

For uniqueness, the reduction applies the multisegment classification of
Kaplan, Lapid and Zou, Theorem 7.5, first to the products and then to the
individual factors viewed as singleton multisegments. Two products are
isomorphic exactly when their central characters agree and a bijection of
blocks matches equal ranks and weakly equivalent factors.
