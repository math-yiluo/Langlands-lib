# The Weyl action on the balanced determinant family

Let `F` be a nonarchimedean local field, `r > 0`, and let `σ` be a central two-cocycle of
`GL_{2r}(F)` with values in `μ_n(F)`, where `n` is nonzero in `F`, with local splitting data
`D`. Write `L̃` for the covered equal-block Levi `leviPreimage (twoBlocks r r hr hr) σ`,
`w̃ = kpSignedBlockWeyl σ hn hr` for the lift of the signed block swap, and `W` for the
conjugation functor `kpEqualBlockWeylConjugate σ D hn hr` on smooth representations of `L̃`.
For `s ∈ ℝ`, `χ_s = coveredLeviBlockRealPowerCharacter B σ (kpBalancedExponents hr s)` is the
character `x ↦ |det x₁|^{-s/2} |det x₂|^{s/2}` of `L̃`, where `x₁, x₂` are the two diagonal
blocks of the image of `x` in `GL_r × GL_r`.

## Results

`kpBalancedCharacter_weyl`: for every `x ∈ L̃`, `χ_s(w̃⁻¹ x w̃) = χ_{-s}(x)`.
`kpBalancedCharacter_comp_weyl` states the same identity as an equality of characters,
`χ_s ∘ (x ↦ w̃⁻¹ x w̃) = χ_{-s}`.

## Definition

`kpBalancedWeylIso hr σ D hn ε A e₀ s`: for a faithful coefficient character `ε`, an
`ε`-genuine smooth representation `A` of `L̃`, an isomorphism `e₀ : W(A) ≅ A` and `s ∈ ℝ`, it
is an isomorphism between `W` applied to the balanced twist of `A` at `s` and the balanced
twist of `A` at `-s`. Here the balanced twist at `s` is
`(coveredLeviBlockRealPowerTwist B σ D ε (kpBalancedExponents hr s)).obj A`, the twist of `A`
by `χ_s`.

## Proofs

The block projections of `w̃ (w̃⁻¹ x w̃) w̃⁻¹ = x` are those of `w̃⁻¹ x w̃` with the two blocks
interchanged (`kpSignedBlockConjugation_blockProjection_zero` and `_one`). Hence the two
determinant norms of `w̃⁻¹ x w̃` are those of `x` in the opposite order, and the exponents
`(-s/2, s/2)` become `(s/2, -s/2)`, the balanced exponents at `-s`.

For the isomorphism, conjugation by any element `g` normalizing a subgroup `M` carries the
twist of a representation by a character `χ₁` to the twist of the conjugated representation
by `χ₁ ∘ (x ↦ g⁻¹ x g)`; on one carrier the two actions are equal by definition. Twisting
`e₀` by `χ_{-s}` then gives the isomorphism with the twist of `A`. The balanced twist and `W`
agree definitionally with the plain twist and with `conjugationFunctor` at `w̃`; these
identifications enter through `eqToIso`.
