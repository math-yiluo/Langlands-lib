# The smooth extension of the invariant integral in split rank at most one from its inputs

Module `Langlands.Representation.RealReductive.InvariantIntegralExtensionRankOneReductionProof`.

## Main result

`invariantIntegralExtensionRankOneReduction :
InvariantIntegralExtensionRankOneReductionStatement`: the smooth extension of the invariant
integral for groups all of whose θ-stable Cartan subalgebras have split rank at most one (`InvariantIntegralExtensionRankOneStatement`)
follows from the inputs of `InvariantIntegralExtensionReductionStatement`.

## Proof

`InvariantIntegralExtensionRankOneStatement` is `InvariantIntegralExtensionStatement` with the
additional hypothesis `R.HasSplitRankAtMostOne`. The proof applies
`invariantIntegralExtensionReduction` to the inputs and the group, and discards that hypothesis.
