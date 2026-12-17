# Stable integral comparison with cameral stabilizers

`MatchedLieIntegrals` formulates the equality of the two stable Lie
integrals for every pair of matching centralizer Haar measures. The
comparison uses the [cameral measure relation](CameralCharacters.md)
and the adjoint orbits in [`LiePicard`](LiePicard.md). The first and
second stabilizers are identified with the cameral tori at \(c\) and
its image under the specified isomorphism of invariant bases.

The equality is the analytic condition in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Theorem 1.12.7. The predicate itself imposes
no compatibility of the ambient groups with the two root data beyond
the given stabilizer identifications. In the application one must
construct the Lie orbits from the paired integral groups and the
matching regular semisimple parameters. The reductions below require
Picard comparisons for those two orbits.

Assume the [cameral measure criterion](CameralCharacters.md)
`CameralHaarStatement`, good characteristic for the pairing, compatibility
of the actions of the common twisting group, the paired isomorphism
conditions and regularity of \(c\). Choose a model of each stabilizer
and corresponding `PicardData`. The following consequences combine
the local mass formula of §§8.2.3–5 with the measure normalization
preceding Theorem 1.12.7.

* `cameralCountComparison_iff_lie` relates equality for a given matched
  pair of measures to the [index relation on the counts](CameralCounts.md).
  If the counts satisfy that relation, take the chart and morphism
  witnessing it. The measure criterion gives matching along this very
  morphism. `PicardData.balanced_iff` then gives the equality. Conversely,
  a witness for the matching measures provides a chart and morphism
  for which the same equivalence gives the count relation.
* `matchedLieIntegrals_iff` makes the equivalence uniform in the measures.
  To obtain the count relation, choose a Haar measure on the first
  torus and take its partner by the criterion. The witness to matching
  ensures that the partner is Haar. In the opposite direction use the
  first equivalence for each pair.
* `matchedLieIntegrals_iff_one` consequently reduces the assertion for
  every pair to equality for one matched pair. In
  `cameralCountComparison_change_model` the assertion for every pair
  serves as the common condition for two choices of Picard models
  and presentations. Thus the truth of the index relation is independent
  of these choices even when the individual counts change.

The equality of counts required in the local application of §8.8.7
remains a separate geometric input.
