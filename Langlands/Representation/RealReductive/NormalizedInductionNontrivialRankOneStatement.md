# Normalized induced representations of nonzero representations in split rank at most one

`Langlands.RealReductive.NormalizedInductionNontrivialRankOneStatement R` is

`R.HasSplitRankAtMostOne → NormalizedInductionNontrivialStatement R`,

the statement `NormalizedInductionNontrivialStatement` of the module
`InducedCartanCharacterReductionStatement` (the first of the four parts into which that module
splits item S14.6 `InducedCartanCharacterStatement` of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md))
with the one extra hypothesis `R.HasSplitRankAtMostOne` on `R` (module `SplitRankOne`): every
θ-stable Cartan subalgebra `𝔥` of `R` satisfies `R.splitRank 𝔥 ≤ 1`, that is
`dim(𝔥 ∩ 𝔭) - dim 𝔞_G ≤ 1`, where `𝔞_G = R.lieSplitComponent` is the Lie algebra of the split
component `A_G`.

Nothing else changes: the definition is the implication, at the same universe parameters `u`,
`v`, `w` (`w` is the universe of the Hilbert spaces of the representations `σ` of `M`), and its
conclusion is the published statement for the same `R`. Unfolded, it says: if `R` has split rank
at most one and connected real points (`R.IsConnectedRealPoints`), then for every parabolic pair
`P = MAN` of `R`, every Hilbert representation `σ` of `M = P.zeroLeviSubgroup` on a nonzero space
and every `ν ∈ 𝔞_ℂ^*` (`P.ComplexDual`), the space of the normalized induced representation
`P.normalizedInduction σ ν` is nonzero.

The parabolic pairs of such groups `R` are described on the page of
`InducedCartanCharacterRankOneStatement`: either `𝔞 = 𝔞_G`, so that `N = 1` and `MA = G`, or the
pair is minimal and `M` is compact.

## Source

The induced representation is that of Knapp, *Representation Theory of Semisimple Groups: An
Overview Based on Examples* (Princeton, 1986), Ch. VII, §1, (7.2), printed p. 168, as defined in
the module `Induction` (normalized induction from `MAN`, completed in the norm
`‖F‖² = ∫_K ‖F(k)‖² dk`) and the module `InducedRepresentation`. The rank-one restriction is
derived: it adds the hypothesis `R.HasSplitRankAtMostOne` to `NormalizedInductionNontrivialStatement`
and changes nothing else.
