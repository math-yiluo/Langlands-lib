# From the realized models to ECR2 and the swap

`swapRealization` proves `SwapRealizationStatement`. Both conclusions
come from the hypotheses bundled in `SwapRealization`. No further
analytic input is used.

## ECR2 at the co-tempered parameters

For a co-tempered parameter `ψ` of `G`, the proof applies
`AubertFamily.ecr2_of_ordered` to the ordered row `H.rows` at the key
`G.key ψ`. It also uses the ordered transfer hypothesis
`OrderedAubertStatement`, the Library theorems `starCatalog` and
`swapLabels`, the duality `H.duality`, the tempered input and the
identities `U.Assigned`, `U.Star` and `U.Virtual`.

## The fields of `SwapAnalysis`

* `lift`: this is the extension condition `StarCommonField.ext`.
* `ground`: at any index `Y`, `indexParameter` supplies a parameter.
  This gives a key over `Y`, and `StarFieldModels.agrees` at that key
  identifies the Weil coordinates with the fixed base identification.
* `dual`: rewriting `M.rep` as the representatives of `BlockParameters`
  (by `StarCommonField.rep`) turns the required trace formula into
  `BlockParameters.dual`.
* `closed`: at the ambient index, `indexParameter` gives a tempered
  parameter fixed by the swap. That parameter is therefore co-tempered.
  The exchange in its ordered row is a permutation `σ`, and the
  existence part of `fieldComponent` turns it into the field swaps
  `M.Swapped b (σ b)`.
* `component`: given any permutation `σ` that realizes the field
  swaps, and any required row, the exchange in that row gives a
  permutation `τ` with a component comparison. The uniqueness part of
  `fieldComponent` transfers this comparison from `τ` to `σ`.
* `signed`: this is `ArthurPresentation.signed` applied to
  `H.operators`. On each inducing class, `arthurPacketRealized` gives
  the normalized unit and natural, composable translates of the
  normalized operators. `GeneralLinear.exists_twists` descends the
  standard module operators to Levi twists that carry the given block
  automorphisms. As a result, the lift action and the involutivity
  equations of `ArthurPresentation` apply to these twists, and so does
  the product identity for this very descent.
* `compare`: from the equations `q.gl j = σ (p.gl j)` and the field
  swaps of `σ`, the proof gets the pointwise swaps that `H.pairs`
  requires. That gives `MatchedInductions` and, when `p.t = 1`,
  `ArthurPresentation` for `q`. The tempered input makes the labels
  of the original residual packet injective. By `Swap.old_simple` they
  are then injective on `Y.swap.old`, and the duality is injective
  too. Hence the matching of residual labels in `MatchedInductions`
  equals every matching that satisfies `AssignedBy`: compare inverse
  images under the given equivalence. `MatchedInductions.comparison`
  substitutes this equality into the induction and operator
  comparisons. In the one-block case it applies
  `ArthurPresentation.signed` to the tempered presentation `q`.
