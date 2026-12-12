# The regularity of the invariant integral in split rank at most one from its inputs

Module `Langlands.Representation.RealReductive.InvariantIntegralRegularityRankOneReductionProof`.

## Main result

`invariantIntegralRegularityRankOneReduction :
InvariantIntegralRegularityRankOneReductionStatement`: the regularity of the invariant integral
for groups all of whose θ-stable Cartan subalgebras have split rank at most one (`InvariantIntegralRegularityRankOneStatement`) follows
from the inputs of `InvariantIntegralRegularityReductionStatement`.

## Proof

`InvariantIntegralRegularityRankOneStatement` is `InvariantIntegralRegularityStatement` with the
additional hypothesis `R.HasSplitRankAtMostOne`. The proof applies
`invariantIntegralRegularityReduction` to the inputs and the group, and discards that
hypothesis.
