# Normalized operators made holomorphic by a scalar factor

This module extends the holomorphy calculus of normalized intertwining operators to operators
multiplied by an entire scalar function. It is the form in which Mœglin and Waldspurger,
*Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), treat operators with at most a simple
pole: in the proof of §I.6.2 (i), printed pp. 619–620, the operator `N(w, π, ·)` is multiplied by
the factor that cancels the expected pole, and the descent of §I.6.3, printed p. 623, is applied
to the product. The statements below are the derived bookkeeping of that argument; the module
proves all of them.

## The predicate

`IsScaledHolomorphicAt F ψ ν σ π g s` says that `g · N(σ, π, ·)` has a presentation regular at
`s`: there are a normalized presentation `P₀` of `N(σ, π, ·)` (`IsNormalizedPresentation`) and a
rational family `Q` with `Q.IsRegularAt s` and

`P₀.den(s') · Q.num(s') = (Q.den(s') · g(s')) · P₀.num(s')` for every `s'`,

so that `Q` presents `s' ↦ g(s') N(σ, π, s')`. This is the shape of the conclusions of
`DiscretePairPoleStatement` and `SpehDiscretePairSimplePoleStatement`, where
`g(s') = 1 - q^(-(ℓ(s') - c))` for a linear form `ℓ`: then the predicate says that `N(σ, π, ·)`
has at most a simple pole along `ℓ = c` near `s`.

## Elementary facts

- `analyticOnNhd_comp_affine` and `analyticOnNhd_comp_pair`: an entire function composed with
  `w ↦ (w_{k i} + v_i)_i`, or with `w ↦ (w_{i₀}, w_{i₁})`, is entire (composition with a
  continuous affine map).
- `isScaledHolomorphicAt_congr` transports the predicate along heterogeneous equalities of the
  rank, the shape, the blocks, the scalar factor, the parameter and the permutation (by
  substitution);
  `IsScaledHolomorphicAt.congr_fun` replaces `g` by a function with the same values, and
  `heq_scalar_of_eq` produces the heterogeneous equality of scalar factors on `ℂ^n` and `ℂ^{n'}`
  for `n = n'`.
- `IsNormalizedHolomorphicAt.isScaledHolomorphicAt_one`: holomorphy is the case `g = 1`.
  `IsNormalizedHolomorphicAt.isScaledHolomorphicAt_regular`: if `N(σ, π, ·)` is holomorphic at
  `s`, then `r · N(σ, π, ·)` has a presentation regular at `s` for every regular function `r`;
  the presentation is the given one with numerator scaled by `r` (`RationalFamily.scale`).
- `RationalFamily.smul_num_eq_of_scaled`: if `P` presents `(Bf / A) · R₀`, i.e.
  `(A · R₀.den) · P.num = (P.den · Bf) · R₀.num`, and `Q` presents `g · P`, then
  `(A · R₀.den) · Q.num = (Q.den · Bf g) · R₀.num`, when `A`, `Bf` and `g` are entire.
  `RationalFamily.scaled_of_smul_num_eq` is the converse, when `A · R₀.den` does not vanish
  identically. Both identities are checked on the open set where the cancelled denominator does
  not vanish and extended by `RationalFamily.smul_num_eq_of_isOpen` (identity theorem).

## Composition and block-diagonal permutations

`isScaledHolomorphicAt_mul_of_length_additive`: if the lengths of `σ` and `τ` add, `N(σ, π, ·)`
is holomorphic at `s` and `g · N(τ, σπ, ·)` has a presentation regular at `σs` for an entire `g`,
then `(g ∘ σ) · N(τσ, π, ·)` has a presentation regular at `s`. Proof: the composite
`RationalFamily.compose` of the two regular presentations is regular at `s`. A normalized
presentation of `N(τσ, π, ·)` is built from chosen pair factors and an unnormalized
presentation (`normalizedScale`). The cocycle relation for length-additive pairs
(`cocycleAt_of_length_additive` with `integralCocycle`) relates the three normalized
presentations at the parameters `t` where the given normalized presentation of `N(τ, σπ, ·)` is
regular at `σt`, an open dense set (`isOpen_dense_regular`). There the scaled relation of the composite follows, and
`smul_num_eq_of_isOpen` extends it to all parameters.

`stagesNumerator_smul_eq`: if the inner numerators of two families of inner operators satisfy
`c_g · Q_g.num = d_g · Q'_g.num`, then the numerators in stages satisfy
`(∏ c_g) · num = (∏ d_g) · num'`. The inner relations give the relation of the induced block
maps (`inducedBlockMap_smul`), which is carried through the coarse-stage equivalences and the
casts that define `stagesNumerator`, all linear.

`isScaledHolomorphicAt_blockDiagonal`: if every inner operator `g_k N(σ_k, δ_k, ·)` has a
presentation regular at `u_k`, then the operator of the block-diagonal permutation, scaled by the
product of the `g_k` evaluated at the inner parameters, has a presentation regular at the
flattened parameter. The presentation is the family in stages (`stagesFamily`) of the inner
regular presentations; its denominator is the product of the inner denominators, and
`stagesNumerator_smul_eq` gives the relation with the family in stages of the inner normalized
presentations, which is a normalized presentation of the block-diagonal operator.

## Three blocks

For three blocks `ρ = (ρ₀, ρ₁, ρ₂)`:

- `isScaledHolomorphicAt_swapFirstPair`: if `g · N((0 1), (ρ₀, ρ₁), ·)` has a presentation
  regular at `(w₀, w₁)`, then `w' ↦ g(w'₀, w'₁) N((0 1), ρ, w')` has one regular at `w`. This is
  `isScaledHolomorphicAt_blockDiagonal` for the refinement of the three blocks into the pair
  `(ρ₀, ρ₁)` and the single block `ρ₂`, with the factor `1` on the single block, transported
  along the identification of the flattened data with `ρ`.
- `isScaledHolomorphicAt_moveLastToFront`: if `g · N((0 1), (ρ₀, ρ₂), ·)` has a presentation
  regular at `(w₀, w₂)` and `N((0 1), (ρ₁, ρ₂), ·)` is holomorphic at `(w₁, w₂)`, then
  `w' ↦ g(w'₀, w'₂) N((0 1)(1 2), ρ, w')` has a presentation regular at `w`. The permutation is
  the length-additive product of `(1 2)` and `(0 1)`: `isNormalizedHolomorphicAt_swapLastPair`
  gives holomorphy of the first factor, `isScaledHolomorphicAt_swapFirstPair` scaled holomorphy
  of the second on `(ρ₀, ρ₂, ρ₁)`, and `isScaledHolomorphicAt_mul_of_length_additive` combines
  them.
- `firstSplit_refinedScaledHolomorphy`: for the blocks `(ρ₀, ρ₁, π₁)` of the refinement of
  `(π₀, π₁)` that splits the first block, if `g · N((0 1), (ρ₀, π₁), ·)` has a presentation
  regular at `(s₀ + x₀, s₁)` and `N((0 1), (ρ₁, π₁), ·)` is holomorphic at `(s₀ + x₁, s₁)`, then
  `w ↦ g(w₀, w₂) N((0 1)(1 2), (ρ₀, ρ₁, π₁), w)` has a presentation regular at
  `(s₀ + x₀, s₀ + x₁, s₁)`. This is `isScaledHolomorphicAt_moveLastToFront` transported to the
  flattened shape and parameter of the refinement.

## Descent with scalar weights

`exists_relation_of_chamberComparison`: let `Q` present a family `I(π, t) → I(ρ, η t)` and let
`E t : I(σπ, σt) → I(ρ, η t)` be injective and given by a fixed map on the compact charts.
Suppose that on a nonempty open set `U`, where the unnormalized presentation `P₀` is regular and
the entire function `a` does not vanish, `a · Q = b · E ∘ P₀` for an entire function `b`. If `Q`
is regular at `s`, there is a presentation `R` of a family `I(π, t) → I(σπ, σt)`, regular at
`s`, with `(a · P₀.den) · R.num = (R.den · b) · P₀.num`. Proof: on the nonempty open set where
moreover `Q` is regular, the numerator of `Q` lies in the image of `E`
(`RationalFamily.range_num_le_of_isOpen`), so `Q` descends through `E` to a family `R` with the
same denominator (`RationalFamily.exists_imageDescent`). The relation holds after applying the
injective `E` on that open set and extends by `smul_num_eq_of_isOpen`.

`exists_relation_of_pullbackComparison`: let `u(t)_j = t_{f j} + v_j`, let
`E t : I(π, t) → I(ρ, u t)` and the injective `D t : I(σπ, σt) → I(τρ, τ u(t))` be given by fixed
maps on the compact charts, and let `R` present `(Bf / A) · R₀`. Suppose that on a nonempty open
set `W` the families `P₀` and `R₀ ∘ u` are regular, `D t ∘ P₀(t) = R₀(u t) ∘ E t`,
`A(u t) = a(t) ≠ 0` and `Bf(u t) = b(t)` for entire `a`, `b`. If `R` is regular at `u s`, there is
a presentation `R'` of a family `I(π, t) → I(σπ, σt)`, regular at `s`, with
`(a · P₀.den) · R'.num = (R'.den · b) · P₀.num`. Proof: the affine pullback of `R` along `u`,
composed with `E` (`RationalFamily.affinePullback`), is regular at `s`; on `W` it equals
`(b / a) · D ∘ P₀`, and `exists_relation_of_chamberComparison` applies.

`isScaledHolomorphicAt_of_fixedRefinementStageMaps` is the scaled form of
`normalizedHolomorphicAt_of_fixedRefinementStageMaps`: with the same data and hypotheses (fixed
injective embeddings of the blocks of `π` into inner inductions of the blocks of `ξ`, the affine
map `u(t)_{(i, j)} = t_i + v_{(i, j)}`, the chamber condition and the agreement of the
normalizing factors on a convergence chamber), if `g · N(τ, ξ, ·)` has a presentation regular at
`u s` for an entire `g`, then `(g ∘ u) · N(σ, π, ·)` has a presentation regular at `s`. Proof:
as for `normalizedHolomorphicAt_of_fixedRefinementStageMaps`,
`orderedRefinementInducedIntegralSquare` gives the induced-in-stages maps and the commutation of
the standard integrals with them on the convergence chambers. Pair factors and an unnormalized
presentation of `σ` are chosen. `RationalFamily.smul_num_eq_of_scaled` turns the hypothesis into
a presentation of `(Bf / A) · R₀` with `A` the normalizing numerator of `τ` and `Bf` its
normalizing denominator times `g`. `exists_relation_of_pullbackComparison` with
`a = normalizingNumerator σ L` and `b = normalizingDenominator σ L e · (g ∘ u)` gives a
presentation regular at `s`, and `RationalFamily.scaled_of_smul_num_eq` with the normalized
presentation `normalizedScale` of `N(σ, π, ·)` gives the conclusion.

`isScaledHolomorphicAt_of_firstBlockEmbedding` is the scaled form of the splitting of the first
block (MW §I.6.3, printed p. 623). Let `π₀` embed into `I((ρ₀, ρ₁), x)` and let the pair factors
of `(π₀, π₁)` split as those of `(ρ₀, π₁)` and `(ρ₁, π₁)` shifted by `x₀` and `x₁`
(`IsPairFactorSplitting`). If `g · N((0 1), (ρ₀, π₁), ·)` has a presentation regular at
`(s₀ + x₀, s₁)` for an entire `g` and `N((0 1), (ρ₁, π₁), ·)` is holomorphic at
`(s₀ + x₁, s₁)`, then `t ↦ g(t₀ + x₀, t₁) N((0 1), π, t)` has a presentation regular at `s`.
Proof: `isScaledHolomorphicAt_of_fixedRefinementStageMaps` for the refinement that splits the
first block, with the stage maps, chamber condition and factor agreement of the unscaled
splitting (`firstSplitStageMaps`, `firstSplit_chamber`, `firstSplit_factors`) and the refined
scaled holomorphy `firstSplit_refinedScaledHolomorphy`, applied to the entire function
`w ↦ g(w₀, w₂)`.
