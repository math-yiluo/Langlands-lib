# Transfer of translation polynomials

Two statements about `IsTranslationPolynomialSolution t D Φ`, which says that
`∑_{k ≤ deg D} D_k Φ(tᵏ g) = 0` for all `g ∈ G(𝔸)`. Here `G` is a group scheme over a number field
`F`, the functions are complex functions on `G(𝔸)` and `D` is a complex polynomial.

- `IsTranslationPolynomialSolution.of_left_mul`: let `κ ∈ ℂ` and `s, t₁ ∈ G(𝔸)`. If
  `Φ(g) = κ Φ₁(s g)` for all `g` and `IsTranslationPolynomialSolution t₁ D Φ₁`, then
  `IsTranslationPolynomialSolution (s⁻¹ t₁ s) D Φ`.
- `IsTranslationPolynomialSolution.mul_sum`: let `S` be a finite set of indices, `c_v` complex
  coefficients and `ρ` a complex function on `G(𝔸)`. If `ρ(t g) = ρ(g)` for all `g` and
  `IsTranslationPolynomialSolution t D (Φ v)` for every `v ∈ S`, then
  `IsTranslationPolynomialSolution t D (g ↦ ρ(g) ∑_{v ∈ S} c_v Φ v (g))`.

## Proof

The first uses `(s⁻¹ t₁ s)ᵏ = s⁻¹ t₁ᵏ s` (`conj_pow`), so that
`Φ((s⁻¹ t₁ s)ᵏ g) = κ Φ₁(t₁ᵏ (s g))`, and the sum for `Φ` at `g` is `κ` times the sum for `Φ₁` at
`s g`. The second uses `ρ(tᵏ g) = ρ(g)`, proved by induction on `k`, and exchanges the two finite
sums; each inner sum over `k` vanishes by hypothesis.
