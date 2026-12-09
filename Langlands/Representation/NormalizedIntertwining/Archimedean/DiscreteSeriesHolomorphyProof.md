# Proof of MW Proposition I.10 for archimedean discrete series

`discreteSeriesHolomorphy` proves `DiscreteSeriesHolomorphyStatement`. Take `F = ℝ` with `realParameterSystem` or `F = ℂ` with `complexParameterSystem`, and `a ∈ Fˣ`. Let the blocks `δ_j` be irreducible admissible discrete series blocks (`IsDiscreteSeriesBlock`), let `σ ∈ S_r`, and let `s ∈ ℂ^r` satisfy `Re(s_i - s_j) > -1` for all `i < j`. Then the normalized operator `N(σ, δ, ·)` (for `ψ_a`) is holomorphic at `s`, and every value of it at `s` is nonzero. This is Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. École Norm. Sup. (4) 22 (1989), Proposition I.10, printed pp. 639–640, for discrete series blocks. [Original edition](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)

The proof uses the normalized cocycle only on tuples of irreducible admissible discrete series blocks, `DiscreteSeriesNormalizedCocycleFor`. Over `ℝ` this is `realDiscreteSeriesNormalizedCocycle`, and over `ℂ` it is `ComplexAdjacent.discreteSeriesNormalizedCocycle_complex`. The general cocycle `NormalizedCocycleStatement` is not used. Tempered holomorphy and nonvanishing come from `temperedHolomorphy`.

## Real adjacent exchanges in the open unit strip

`realDiscreteSeriesAdjacentHolomorphy_of_cocycle` derives `DiscreteSeriesAdjacentHolomorphyFor ℝ realParameterSystem` from the discrete series cocycle and real tempered holomorphy. This is the holomorphy of an adjacent exchange of real discrete series blocks when `|Re(s_i - s_j)| < 1`. The argument is the slice argument of `realDiscreteSeriesAdjacentHolomorphyReduction` in `RealDiscreteSeriesAdjacentHolomorphyReductionProof`, and its private lemmas are opened from that module. The one change is in the private lemma `realSliceDivision_of_cocycleAt`. There the cocycle relation between an adjacent exchange `σ` and its inverse is the hypothesis `NormalizedCocycleAt realParameterSystem a σ σ⁻¹ π` for the fixed blocks `π`. The main proof supplies it from the discrete series cocycle, because the blocks are discrete series.

- For a nonnegative real difference, tempered holomorphy at an ordered center gives a presentation that is regular at the center. On the complex line through the center that moves only the adjacent difference, the transported numerator is weakly analytic and the denominator is nonzero at the center. The divided-slice lemma, with no pole to remove, and the compact presentation shift then give holomorphy at `s`.
- For a negative real difference, the reverse exchange at the reflected ordered center has an injective numerator. This follows from tempered nonvanishing and from irreducibility of the induced representation in the strip (`realDiscreteSeriesStripIrreducibility`). By the cocycle with the identity presentation, the composite of the two cleared numerators is a scalar. Weak analytic division then removes the possible pole of the forward exchange on the line, and the compact presentation shift extends the result to `s`.

`realDiscreteSeriesAdjacentInversionHolomorphy` combines this with tempered holomorphy for nonnegative real differences (`discreteSeries_adjacent_holomorphicAt`). It gives holomorphy of real adjacent exchanges whenever the real difference is `> -1`.

## Holomorphy

`discreteSeriesInversionHalfPlane` gives `DiscreteSeriesInversionHolomorphyFor F S {r | -1 < r}` for both fields: `N(σ, δ, ·)` is holomorphic at `s` when every inversion `(i, j)` of `σ` has `Re(s_i - s_j) > -1`. Over `ℂ` it is unconditional. Over `ℝ` its premise is the real adjacent result above. The hypothesis of Proposition I.10 bounds every pair `i < j` and in particular every inversion of `σ`.

## Nonvanishing

`discreteSeriesHolomorphyFor_of_discreteSeriesCocycle` proves `DiscreteSeriesHolomorphyFor F S` for any parameter system whose discrete parameters have real exponent zero. Its hypotheses are the discrete series cocycle, tempered holomorphy and nonvanishing, and inversion holomorphy in the half-plane `> -1`. Discrete series blocks are then tempered (`isTempered_of_isDiscreteSeries`).

Let `ρ` be the inverse of the permutation sorting `i ↦ -Re(s_i)`, so `t = ρs` has decreasing real parts, and write `σ = (σρ⁻¹)ρ`.

- Inversion holomorphy gives a regular presentation of `N(ρ, δ, ·)` at `s`, with value `C`. It also makes the arrow `N(ρ, ρ⁻¹ρδ, ·)` regular at `ρ⁻¹t`.
- Tempered holomorphy at `t` makes `N(ρ⁻¹, ρδ, ·)` regular at `t`.
- `bijective_comp_of_cocycleAt` uses the cocycle at fixed blocks for `ρ, ρ⁻¹` and for `ρ⁻¹, ρ`, together with the identity presentation (`exists_identity_presentation`). It shows that both consecutive composites of these values are bijective. Hence `C` is bijective (`normalizedValue_bijective_of_inverseAt`).
- Tempered nonvanishing gives a nonzero value `D` of `N(σρ⁻¹, ρδ, ·)` at `t`. For any value `E` of `N(σ, δ, ·)` at `s`, the cocycle at fixed blocks gives `E = D ∘ C` (`normalizedValue_compAt`). Since `C` is surjective, `E = 0` would force `D = 0`.

`discreteSeriesHolomorphy` applies this theorem to `ℝ` and to `ℂ`.
