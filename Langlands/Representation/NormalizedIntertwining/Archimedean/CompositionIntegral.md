# The intertwining integral of a length-additive product

This module proves that, for a length-additive product `τσ` of block
permutations, the composite of the intertwining integrals for `σ` and for `τ`
is the intertwining integral for `τσ` wherever the latter converges
absolutely. This is the classical relation `M(τσ) = M(τ) M(σ)` for
`ℓ(τσ) = ℓ(τ) + ℓ(σ)`, property (J2) of J. Arthur, *Intertwining operators
and residues I. Weighted characters*, J. Funct. Anal. 84 (1989), §1, printed
p. 26. The Lean statement assumes absolute convergence of the integral for
`τσ`.

## Results

- `continuous_of_mem_inducedKFinite`: a `K`-finite function of the block
  induction `I(π, s)` is continuous.
- `weylRepresentative_inv_mul_inversionRadical_of_length_additive`: if
  `n_{τσ}(z) = w_τ n_σ(x) w_τ⁻¹ n_τ(y)` and the lengths add, then
  `w_{τσ}⁻¹ n_{τσ}(z) g = w_σ⁻¹ n_σ(x) (w_τ⁻¹ n_τ(y) g)`.
- `isIntertwiningIntegral_comp`: let `μ` be an additive Haar measure on `F`
  and let `ℓ(τσ) = ℓ(τ) + ℓ(σ)`. Suppose `A₂ : I(π, s) → I(σπ, σs)` is the
  intertwining integral for `σ` at `s` (`IsIntertwiningIntegral μ σ π s A₂`),
  and `A₁ : I(σπ, σs) → I(τσπ, τσs)` is the one for `τ` at `σs` on the
  permuted shape. Suppose also that, for every `K`-finite `f` and every `g`,
  the function `x ↦ f(w_{τσ}⁻¹ n_{τσ}(x) g)` is integrable for the
  coordinate measure. Then `A₁ ∘ A₂` (`coefficientIntertwinersComp A₂ A₁`)
  is the intertwining integral for `τσ` at `s`.

## Proof

`isIntertwiningIntegral_comp` applies `IsIntertwiningIntegral.compPermuted` in
`SingletonStrictCone`, with the two operators in the order of composition.

The second result follows from `weylRepresentative_mul_of_length_additive`
(`CompositionGeometry`) and a group computation.

For `isIntertwiningIntegral_comp`, integrability is the hypothesis. For the
value, `exists_inversionProduct` gives a measure-preserving map `c` from the
product of the coordinate spaces of `σ` and of `τ` onto the coordinate space
of `τσ`, with `n_{τσ}(c(x, y)) = w_τ n_σ(x) w_τ⁻¹ n_τ(y)`. The integrand
`Φ(z) = f(w_{τσ}⁻¹ n_{τσ}(z) g)` is continuous because `n_{τσ}` is
(`continuous_inversionRadical`). The change of variables along `c` therefore
turns the integral of `Φ` into an integral over the product, and
`Φ ∘ c` is integrable there. Fubini's theorem (`integral_prod_symm`) writes it
as an iterated integral, inner integral over `x`, outer over `y`. By the
second result the inner integral is
`∫ f(w_σ⁻¹ n_σ(x) (w_τ⁻¹ n_τ(y) g)) dx = (A₂ f)(w_τ⁻¹ n_τ(y) g)`, by the
hypothesis on `A₂`. The outer integral is then `(A₁ (A₂ f))(g)`, by the
hypothesis on `A₁`.
