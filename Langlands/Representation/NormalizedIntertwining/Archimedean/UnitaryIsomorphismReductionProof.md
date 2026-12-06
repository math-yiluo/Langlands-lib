# Proof of the reduction of the archimedean unitary isomorphism statement

`unitaryIsomorphismReduction` proves `UnitaryIsomorphismReductionStatement`: the archimedean
cocycle relation `NormalizedCocycleStatement` and the holomorphy at unitary inversion
differences `UnitaryInversionHolomorphyStatement` imply `UnitaryIsomorphismStatement`,
Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, §I.1 (3), for `GL_N(ℝ)` and `GL_N(ℂ)`.
The case `F = ℝ` of the conclusion is `unitaryIsomorphismFor_of_cocycle_holomorphy` applied
to the cases `F = ℝ` of the two hypotheses, and likewise for `ℂ`.

## The identity permutation

For `σ = 1` the shape, blocks and parameters `permutedShape B 1`, `permutedBlocks 1 π` and
`permutedParameter 1 t` are `B`, `π` and `t` by definition, so `identityPresentation π` is a
meromorphic presentation with denominator `1`, numerator the identity map of `(𝔤, K)`-modules
(`HarishChandraPair.coefficientIntertwinersId`) and chart numerator the identity;
`identityPresentation_value_apply` says its value at every `t` is the identity.

`IdentityPresentation` proves that this family presents the unnormalized integral for every Haar measure and the normalized operator for every choice of block parameters. For the identity permutation the inversion coordinates are empty, the product measure is a point mass, and both normalizing products are `1`.
- `exists_identity_presentation`: a permutation `τ = 1` has a normalized presentation that is
  regular at every `t` with bijective values.

## Composites of mutually inverse permutations

`bijective_comp_of_mul_eq_one`: let `σ' σ = 1`, let `P` and `Q` be normalized presentations
of `N(σ, π, ·)` and `N(σ', σπ, ·)`, regular at `s` and at `σs`, and let `R` be the
presentation of `N(σ'σ, π, ·)` of `exists_identity_presentation`. The cocycle relation gives
`den_R(s) • num_Q(σs) ∘ num_P(s) = (den_P(s) den_Q(σs)) • num_R(s)`, and clearing the three
nonzero denominators (`comp_eq_of_scaled`, for linear maps between arbitrary complex vector
spaces) gives `value_Q(σs) ∘ value_P(s) = value_R(s)`, which is bijective.

## The reduction

`unitaryIsomorphismFor_of_cocycle_holomorphy`. Let the blocks of `π` be irreducible
admissible and unitarizable and `Re(s_i - s_j) = 0` on `inv(σ)`. Holomorphy at `s` is the
holomorphy hypothesis. Let `A = value_P(s)` be a value, for a normalized presentation `P`
regular at `s`.

- The blocks of `σπ` are those of `π` permuted, and `inversionDifference_zero_inv` shows
  that `σs` satisfies the hypothesis for `σ⁻¹`: an inversion `(i, j)` of `σ⁻¹` gives the
  inversion `(σ⁻¹ j, σ⁻¹ i)` of `σ`. The holomorphy hypothesis gives a normalized
  presentation `Q` of `N(σ⁻¹, σπ, ·)` regular at `σs`, and `bijective_comp_of_mul_eq_one`
  with `σ⁻¹ σ = 1` makes `value_Q(σs) ∘ A` bijective.
- The same step for `σπ`, `σ⁻¹` and `σs` gives a normalized presentation `R` of
  `N((σ⁻¹)⁻¹, σ⁻¹σπ, ·)` regular at `σ⁻¹σs` with `value_R ∘ value_Q(σs)` bijective.
- `bijective_of_comp_bijective`: if `g ∘ f` and `h ∘ g` are bijective, then `f` is injective,
  `g` is injective, and for every `b`, surjectivity of `g ∘ f` gives `a` with
  `g(f(a)) = g(b)`, hence `f(a) = b`. With `f = A` and `g = value_Q(σs)`, `A` is bijective.
