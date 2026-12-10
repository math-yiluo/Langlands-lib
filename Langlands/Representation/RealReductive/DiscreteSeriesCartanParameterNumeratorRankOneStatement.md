# The discrete series of a regular parameter on a compact Cartan subgroup in split rank at most one

`Langlands.RealReductive.DiscreteSeriesCartanParameterNumeratorRankOneStatement R` is the
implication

`R.HasSplitRankAtMostOne → DiscreteSeriesCartanParameterNumeratorStatement R`,

at the universes `u` (of `𝔸`), `v` (of `G`) and `w` (of the Hilbert spaces of the
representations), the same as those of `DiscreteSeriesCartanParameterNumeratorStatement`. That
statement (module `DiscreteSeriesCartanCharacterReductionStatement`) is part (a′) of the statement
S14.5 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md),
`DiscreteSeriesCartanCharacterStatement`: for `R` with connected real points and connected `⁰G`,
if the restriction of `δ` to `⁰G` is the discrete series of regular parameter `λ₀` on a compact
Cartan subalgebra `𝔱 ⊆ 𝔥` of `⁰𝔤` (`IsDiscreteSeriesOfParameter`) and the positive system of `λ₀`
is the restriction to `𝔱` of a positive system `P₀` of the elliptic Cartan subalgebra `𝔥`, then
`Δ Θ = (−1)^q ε_I(P₀, P) Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η)` on the regular points of the ρ-cover of
`B` for a genuine `η` whose differential restricts to `λ₀` on `𝔱` (`HasSignedCartanNumerator`).

The present statement restricts it to the groups whose θ-stable Cartan subalgebras all have split
rank at most one. `RealReductiveGroup.HasSplitRankAtMostOne` (module `SplitRankOne`) requires
`R.splitRank 𝔥 ≤ 1` for every θ-stable Cartan subalgebra `𝔥`, where the split rank is
`dim(𝔥 ∩ 𝔭) − dim 𝔞_G`, the central split Lie algebra `𝔞_G = R.lieSplitComponent` being removed.
Every other hypothesis and the conclusion are those of
`DiscreteSeriesCartanParameterNumeratorStatement`. The module
`DiscreteSeriesCartanCharacterRankOneStatement` restricts the whole of S14.5 in the same way
(`DiscreteSeriesCartanCharacterRankOneStatement`).

## Scope

The bound is on every θ-stable Cartan subalgebra of `G`, the elliptic one of the statement
included. Examples are `U(p, q)` with `min(p, q) ≤ 1` and the compact groups, for which every
Cartan subalgebra has split rank `0` and the formula is Weyl's character formula.

This file states the theorem and does not prove it.

## References

- Harish-Chandra, *Discrete series for semisimple Lie groups. II. Explicit determination of the
  characters*, Acta Math. 116 (1966), 1–111: §41, Theorem 16, printed p. 96.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: Theorem 12.7, printed p. 436.
