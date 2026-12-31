# Trace descent from the finite blocks

`virtualWeightedFromBlocks` proves `VirtualWeightedFromBlocksStatement`.
Assume `BlockExistenceStatement` and fix a weighted family as in
`VirtualWeightedStatement`. The argument uses the existence hypothesis for
the comparison of weights.

1. `RationalChambers.splitWeightNaturality` compares the two weights for an
   equivariantly split inclusion of an imaginary twist. It uses the standard
   integrals on two blocks at the same level and extends the comparison to
   singular parameters by continuity.
2. `weightNaturality_of_split` applies this result to both axes and the graph
   in the sum of two imaginary twists. The weighted family supplies the
   auxiliary weight on the sum. Projection to the first coordinate gives
   naturality for an arbitrary intertwiner.
3. The first part of `virtualWeightedReduction` now gives existence and
   uniqueness of the linear extension on the span of twisted traces. Its
   second part already gives the uniform Levi level for every extension
   having the prescribed values.

The existence of the regular finite blocks is a hypothesis of this implication.
