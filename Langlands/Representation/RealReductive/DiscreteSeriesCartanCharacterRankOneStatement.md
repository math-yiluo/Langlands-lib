# Characters of discrete series on a compact Cartan subgroup in split rank at most one

`Langlands.RealReductive.DiscreteSeriesCartanCharacterRankOneStatement R` is the implication

`R.HasSplitRankAtMostOne → DiscreteSeriesCartanCharacterStatement R`,

at the universes `u` (of `𝔸`), `v` (of `G`) and `w` (of the Hilbert spaces of the
representations), the same as those of `DiscreteSeriesCartanCharacterStatement`. It is the
statement S14.5 of the
[real reductive groups design](../../../notes/representation/real-reductive-groups-design.md),
`DiscreteSeriesCartanCharacterStatement`, restricted to the groups whose θ-stable Cartan
subalgebras all have split rank at most one. `RealReductiveGroup.HasSplitRankAtMostOne`
(module `SplitRankOne`) requires `R.splitRank 𝔥 ≤ 1` for every θ-stable Cartan subalgebra `𝔥`,
where the split rank is `dim(𝔥 ∩ 𝔭) − dim 𝔞_G`, the central split Lie algebra `𝔞_G =
R.lieSplitComponent` being removed. Every other hypothesis and every conclusion is that of
`DiscreteSeriesCartanCharacterStatement`, whose Markdown page explains them: the alternating Weyl
expansion (a) of `Δ Θ` on the regular points of the ρ-cover `B̃` of a compact (split rank `0`)
Cartan subgroup `B` of `⁰G`, its signed form (a′) for the discrete series of a regular parameter
and (a″) for the limits of discrete series when `⁰G` is connected, and the vanishing and
occurrence of genuine characters of `B̃` in (b).

## Scope

The bound is on every θ-stable Cartan subalgebra of `G`, the compact one of the statement
included, so every θ-stable Cartan subalgebra has split rank `0` or `1`. The group scope is
otherwise that of `DiscreteSeriesCartanCharacterStatement`: the consequent keeps its hypothesis
`R.IsConnectedRealPoints` (module `InnerType`: the image of `G` is the whole hull and lies in
the Zariski closure of its identity component, as for the real points of a connected algebraic
group), while `⁰G` may be disconnected, and the connectedness of `⁰G` remains a hypothesis of (a′) and
(a″) only. Examples are `U(p, q)` with `min(p, q) ≤ 1`, `GL_2(ℝ)` (with `⁰G = SL^±(2, ℝ)`
disconnected), and the compact groups, for which every Cartan subalgebra has split rank `0` and
the formula (a′) is Weyl's character formula.

The character assertions are the specialization of S14.5. Harish-Chandra's Theorem 16
(Harish-Chandra 1966, §41, printed p. 96) gives the discrete-series formula for connected
semisimple groups, the setting fixed in §1, printed pp. 2–3. Knapp's Theorems 12.7 and 12.26
(Knapp 1986, printed p. 436 and pp. 460–467) supply the character and limit formulas for
connected groups, with the integrality conventions of those passages. Knapp 1986, §XII.8,
printed pp. 467–472 (Proposition 12.32, formula (12.78) and Proposition 12.33(d)), constructs
the discrete series and their characters for the groups `M` of the parabolic subgroups `MAN` of a
linear connected semisimple group, which have finitely many components; it serves as a
comparison for the case of a disconnected `⁰G` in S14.5. The general form of the
ρ-cover coefficient assertion (b) is the formulation of `DiscreteSeriesCartanCharacterStatement`.

This file states the theorem and does not prove it.

## References

- Harish-Chandra, *Discrete series for semisimple Lie groups. II. Explicit determination of the
  characters*, Acta Math. 116 (1966), 1–111: §1, printed pp. 2–3; §41, Theorem 16, printed p. 96.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: Theorem 12.7, printed p. 436; §XII.7, Theorem 12.26 and its
  proof, printed pp. 460–467; §XII.8, printed pp. 467–472, Proposition 12.32, (12.78) and
  Proposition 12.33(d).
- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988: §2.3, printed pp. 56–59, for
  θ-stable Cartan subalgebras and their split parts.
