import Langlands.Representation.NormalizedIntertwining.Archimedean.CocycleHaar
import Langlands.Representation.NormalizedIntertwining.Archimedean.ExchangeIdentity

/-!
# Weyl representatives and inversion coordinates in length-additive products over `ℝ` and `ℂ`

For an `RCLike` field `F` and block permutations `σ, τ` with `ℓ(τσ) = ℓ(τ) + ℓ(σ)`, the Weyl
representatives multiply, `w_{τσ} = w_τ w_σ`, and the map
`(x, y) ↦ (w_τ n_σ(x) w_τ⁻¹) n_τ(y)` is parametrized by the inversion coordinates of `τσ`
through a map carrying the product of coordinate measures to the coordinate measure. See the
paired Markdown.
-/
