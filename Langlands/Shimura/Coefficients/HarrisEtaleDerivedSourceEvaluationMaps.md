# Evaluated Harris source-change maps

For an arrow `f : k ⟶ l` of opposite exponents, the mixed diagram has
indices in `Under l` and coefficients on the slice over `Y.obj.obj k`.
`harrisEtaleDerivedMixedEvaluation` evaluates this diagram at `i : Under l`
on actual derived categories. Ordinary evaluation preserves finite limits
and colimits pointwise. Its derived functor commutes with shifts and preserves
distinguished triangles.

The four endpoint isomorphisms apply derived evaluation to the restricted
and reindexed single-degree comparisons, then compose with the evaluation
functor's comparison with `DerivedCategory.singleFunctor`. They identify
the endpoints with the corresponding ordinary sheaves placed in degree `q`.
The ordinary endpoints after reindexing are the components at
`(Under.map f).obj i`.

The source-change isomorphisms apply derived evaluation to the two derived
source changes. The restricted invariant-evaluation isomorphism applies
derived evaluation to the invariant-evaluation comparison after restriction.
`HarrisEtaleDerivedSourceEvaluation` gives the reindexed invariant-evaluation
isomorphism and the evaluated compatibility square.

This is an internal construction from `ExactDerivedEvaluation` and
`HarrisEtaleDerivedSourceChange`. The coefficient diagram, the source maps
and all derived-category choices are those of the imported constructions.

The single-degree recovery of an exact derived square follows from the
formula for its component on a single-degree object. Composing with the
endpoint inverses cancels the comparison factors. Applying
`exactDerivedEvaluation_single` gives the corresponding equation after
evaluation. The two-stage conjugation equation for an exact functor
followed by evaluation uses that theorem once for each functor.
