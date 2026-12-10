# Reduction of the alternating Weyl expansion to its connected and disconnected cases

`DiscreteSeriesCartanExpansionStatement R` is part (a) of `DiscreteSeriesCartanCharacterStatement`,
stated in the module `DiscreteSeriesCartanCharacterReductionStatement`. Its hypotheses are: `R`
has connected real points (so `R` is of inner type and `R₀ = R.zeroReductive hR` is the real
reductive structure on `⁰G`), `𝔥` is a θ-stable Cartan subalgebra of split rank `0`
(`IsEllipticCartan`) with Cartan subgroup `B`, `P` is a positive system of the roots of `𝔥`
(`IsCartanPositiveSystem`), and `μ` is a Haar measure on `⁰G`. Its conclusion: for every discrete
series or nondegenerate limit of discrete series `δ` modulo `A_G`, with `A_G` acting by `χ⁻¹`
(`IsDiscreteSeriesModuloSplit`, `IsNondegenerateLimitModuloSplit`), and every regular character
function `Θ` of `δ`, `Δ Θ = c Σ_{w ∈ W(⁰G, B)} ε_I(w) (w · η)` on the regular points of the
ρ-cover for a genuine character `η` and some `c ∈ ℂ`.

The same module states part (a′), `DiscreteSeriesCartanParameterNumeratorStatement`, and part
(a″), `LimitOfDiscreteSeriesCartanNumeratorStatement`. Both assume `⁰G` connected. Their
conclusion `HasSignedCartanNumerator 𝔥 P₀ P Θ λ` is the expansion with the constant
`c = (−1)^q ε_I(P₀, P)`. They apply to a representation once it comes with data on a compact
Cartan subalgebra `𝔱 ⊆ 𝔥`:

- in (a′), the restriction of `δ` to `⁰G` is the discrete series of the regular parameter `λ₀`
  on `𝔱`, a Lie subalgebra of the Lie algebra `⁰𝔤` of `R₀` (`IsDiscreteSeriesOfParameter` for
  `R₀`, with a Haar measure `μ₀` on `⁰(⁰G)`), and the positive system of `λ₀`
  (`positiveRootsOfForm`) is the restriction to `𝔱` of a positive system `P₀` of `𝔥`;
- in (a″), the restriction of `δ` to the identity component of `⁰G` is the limit of discrete
  series `π(λ₀, Δ⁺)` of data `(𝔱, λ₀, Δ⁺)` on a Lie subalgebra `𝔱` of the Lie algebra of the
  identity component (`IsLimitOfDiscreteSeries` for `R₀.identityComponent`), and `Δ⁺` is the
  restriction to `𝔱` of a positive system `P₀` of `𝔥`.

In both, "`𝔱 ⊆ 𝔥`" means that every element of `𝔱` is, as an element of the ambient algebra
`𝔸`, an element of `𝔥`, and "`α'` is the restriction of `α`" means `α' X = α Y` whenever `X ∈ 𝔱`
and `Y ∈ 𝔥` are the same element of `𝔸`.

The module `DiscreteSeriesCartanExpansionReductionStatement` states what remains to obtain (a)
from (a′) and (a″).

## The statements

- `DiscreteSeriesCartanDataStatement R`: under the hypotheses of (a), if `⁰G` is connected and
  `δ` is a discrete series modulo `A_G` (`IsDiscreteSeriesModuloSplit μ χ δ`), there are `𝔱`,
  `λ₀`, `μ₀` and `P₀` satisfying the hypotheses of (a′) listed above. This is Harish-Chandra's
  parametrization of the discrete series of the connected group `⁰G` by regular parameters on a
  compact Cartan subalgebra of `⁰𝔤` (Harish-Chandra 1966, §41, Theorem 16, printed p. 96; Knapp
  1986, Theorem 9.20, printed p. 310, for the construction and the equivalences, and
  Theorem 12.21, printed pp. 454–455, for exhaustion), applied to `𝔱 = 𝔥 ∩ ⁰𝔤`. That
  intersection is a compact Cartan subalgebra of `⁰𝔤`, because `𝔥` has split rank `0`, so that
  `𝔥 = 𝔱 ⊕ 𝔞_G` with `𝔱` in the Lie algebra of `K`. The roots of `𝔥` vanish on the central
  subalgebra `𝔞_G`, so restriction to `𝔱` is a bijection from the roots of `𝔥` onto the roots of
  `𝔱`, and `P₀` is the set of roots of `𝔥` whose restriction lies in the positive system of `λ₀`.
  The positive system `P` of the hypotheses is not needed by this description; as `P ∪ −P` is
  the set of all roots of `𝔥`, it presents that set as a finite set, from which `P₀` is selected.
- `LimitOfDiscreteSeriesCartanDataStatement R`: under the hypotheses of (a) without `μ`, if
  `⁰G` is connected and `δ` is a nondegenerate limit of discrete series modulo `A_G`
  (`IsNondegenerateLimitModuloSplit hR χ δ`), there are `𝔱`, `λ₀`, `Δ⁺` and `P₀` satisfying the
  hypotheses of (a″) listed above. By the definition of `IsNondegenerateLimit`, the restriction of
  `δ` to `⁰G` is irreducible and is the direct sum of closed subspaces, invariant under the
  identity component, each carrying a limit of discrete series with nondegenerate data on some
  compact Cartan subalgebra. For connected `⁰G` irreducibility leaves one summand. The data are
  moved into `𝔥` by conjugating that compact Cartan subalgebra onto `𝔥 ∩ ⁰𝔤`, and `P₀` is
  obtained from `Δ⁺` by restriction of roots as above (Knapp 1986, §XII.7, printed pp. 460–467,
  for the limits of discrete series and their data).
- `DiscreteSeriesCartanExpansionDisconnectedStatement R`: `DiscreteSeriesCartanExpansionStatement R`
  with the additional hypothesis that `⁰G` is not connected, placed after the binders of `P` and
  `μ`. For such groups the expansion needs the passage from the identity component to finitely
  many components (compare Knapp 1986, §XII.8, Proposition 12.32 and (12.78), printed
  pp. 470–471, for the groups `M`).
- `DiscreteSeriesCartanExpansionRankOneStatement R`: `R.HasSplitRankAtMostOne →
  DiscreteSeriesCartanExpansionStatement R`, part (a) for the groups all of whose θ-stable Cartan
  subalgebras have split rank at most one (module `SplitRankOne`).

## The two implications

- `DiscreteSeriesCartanExpansionReductionStatement R`: (a′), (a″),
  `DiscreteSeriesCartanDataStatement R`, `LimitOfDiscreteSeriesCartanDataStatement R` and
  `DiscreteSeriesCartanExpansionDisconnectedStatement R`, all at the universes `u`, `v`, `w`,
  imply `DiscreteSeriesCartanExpansionStatement R`. The argument is a case distinction: for
  disconnected `⁰G` the expansion is the last hypothesis; for connected `⁰G` the data statements
  supply the hypotheses of (a′) or (a″), whose signed numerator is an expansion with
  `c = (−1)^q ε_I(P₀, P)`. The same implication, applied to the rank-one forms of its hypotheses,
  gives `DiscreteSeriesCartanExpansionRankOneStatement R`.
- `DiscreteSeriesCartanDataReductionStatement R`: the parametrization of the discrete series
  (`DiscreteSeriesParametrizationStatement R`) implies `DiscreteSeriesCartanDataStatement R`. The
  parametrization supplies the parameter on every compact Cartan subalgebra of `⁰𝔤`; what
  remains is the Lie-algebraic part of the description above: `𝔥 ∩ ⁰𝔤` is a compact Cartan
  subalgebra, and positive systems pass between the roots of `𝔱` and those of `𝔥`.

This file states these propositions and proves none of them.

## References

- Harish-Chandra, *Discrete series for semisimple Lie groups. II. Explicit determination of the
  characters*, Acta Math. 116 (1966), 1–111: §41, Theorem 16, printed p. 96.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: Theorem 9.20, printed p. 310; Theorem 12.21, printed
  pp. 454–455; §XII.7, printed pp. 460–467;
  §XII.8, Proposition 12.32 and (12.78), printed pp. 470–471.
