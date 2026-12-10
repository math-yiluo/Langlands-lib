# Proof of the split-rank-at-most-one form of the nonvanishing of induced representations

The module `Langlands.Representation.RealReductive.NormalizedInductionNontrivialRankOneProof`
proves

`normalizedInductionNontrivialRankOne (R : RealReductiveGroup 𝔸 G) : NormalizedInductionNontrivialRankOneStatement R`,

at the universe parameters `u`, `v`, `w` of the statement (module
`NormalizedInductionNontrivialRankOneStatement`).

## Proof

The statement is the implication `R.HasSplitRankAtMostOne → NormalizedInductionNontrivialStatement R`.
The proof discards the hypothesis `R.HasSplitRankAtMostOne` and returns
`normalizedInductionNontrivial R` (module `NormalizedInductionNontrivialProof`), which proves
`NormalizedInductionNontrivialStatement R` for every `R`. The argument there (module
`InductionNontrivial`) averages a continuous function over the compact group `K ∩ M` and uses no
bound on the split rank.
