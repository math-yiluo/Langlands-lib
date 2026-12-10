# Invariance of the inducing character term in split rank at most one

`Langlands.RealReductive.InducingCharacterTermInvarianceRankOneStatement R` is

`R.HasSplitRankAtMostOne → InducingCharacterTermInvarianceStatement R`,

the proposition `InducingCharacterTermInvarianceStatement` of the module
`InducedCartanCharacterReductionStatement` (one of the four parts into which that module splits
item S14.6 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md))
with the one extra hypothesis `R.HasSplitRankAtMostOne` on `R` (module `SplitRankOne`): every
θ-stable Cartan subalgebra `𝔥` of `R` satisfies `R.splitRank 𝔥 ≤ 1`, that is
`dim(𝔥 ∩ 𝔭) - dim 𝔞_G ≤ 1`, where `𝔞_G = R.lieSplitComponent` is the Lie algebra of the split
component `A_G`. Nothing else changes: the definition is the implication, at the same universe
parameters `u`, `v`, `w` (`w` is the universe of the Hilbert spaces of the representations `δ`
of `M`), and its conclusion is the published proposition for the same `R`.

## The conclusion

The conclusion is described on the page of `InducedCartanCharacterReductionStatement`. Assume
that `R` has connected real points. Let `P = MAN` be a parabolic pair of `R`, `δ` a Hilbert
representation of `M = P.zeroLeviSubgroup` with a regular character function `Θ_δ` on
`⁰M = P.zeroLevi.zeroGroup` for a Haar measure of `⁰M` and a character `χ_M` of the split
component of `M`, and `ν ∈ 𝔞_ℂ^*` (`P.ComplexDual`). Then for all `x, y ∈ MA = P.leviSubgroup`
the term

`|D_{MA}(z)|^{1/2} Θ_δ(m) e^{ν(H)}` (`z = m exp H`, `m ∈ M`, `H ∈ 𝔞`)

of `ParabolicPair.inducingCharacterTerm` takes the same value at `y x y⁻¹` as at `x`.

## Source

The term is that of Knapp, *Representation Theory of Semisimple Groups: An Overview Based on
Examples* (1986), §X.3, (10.20)–(10.26), printed pp. 347–350 (connected linear semisimple
groups), as recorded on the page of `InducedCartanCharacterReductionStatement`, which also
explains why it is invariant under conjugation by `MA`. The rank-one restriction is derived: it
adds the hypothesis `R.HasSplitRankAtMostOne` to that proposition and changes nothing else.
