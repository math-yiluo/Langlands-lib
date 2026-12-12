# The Cartan length under translations

The module `Langlands.Representation.RealReductive.CartanLengthMulComparison` proves
`RealReductiveGroup.exists_one_add_cartanLength_le_mul`: for a linear real reductive group `R`
there is `L > 0` such that for all `x, h ∈ G`

`1 + σ(x) ≤ L (1 + σ(x h)) (1 + σ(h))`,

where `σ = R.cartanLength`. This is a weak, multiplicative form of the subadditivity
`σ(x y) ≤ σ(x) + σ(y)` (Harish-Chandra 1975, *Harmonic analysis on real reductive groups I*,
§10, Lemma 1 (6), printed p. 130). It is used to compare the weights `(1 + σ)^{-s}` at `x` and at
`x h` for `h` in a neighbourhood of the identity.

The module also proves

- `RealReductiveGroup.cartanLength_inv`: `σ(g⁻¹) = σ(g)`;
- `RealReductiveGroup.exists_one_add_cartanLength_le_mul_left`: there is `L > 0` with
  `1 + σ(x) ≤ L (1 + σ(h x)) (1 + σ(h))` for all `x, h ∈ G`.

## Proof

The proof uses private declarations of `Langlands.Representation.RealReductive.CartanLengthConjugation`
(opened with `open private`): the faithful complex matrix representation `ρ` of `𝔸` with the
operator norm, the comparison `‖ρ X‖ ≤ C σ(exp X)` and `σ(exp X) ≤ D ‖ρ X‖` for `X ∈ 𝔭`
(`exists_matrix_norm_comparison`), and the polar formulas `‖ρ(k exp X)‖ = ‖exp(ρ X)‖`,
`‖ρ((k exp X)⁻¹)‖ = ‖exp(−ρ X)‖` (`matrix_norm_polar`).

Write `x = k₁ exp X₁`, `x h = k₂ exp X₂` and `h = k₃ exp X₃` in the Cartan decomposition, so that
`σ(x) = σ(exp X₁)` and so on (`cartanLength_mul_exp_mul`). Since `ρ X` is self-adjoint,
`‖exp(±ρ X)‖ ≤ exp ‖ρ X‖`. From `x = (x h) h⁻¹` and `x⁻¹ = h (x h)⁻¹` and submultiplicativity of
the operator norm, `‖exp(ρ X₁)‖` and `‖exp(−ρ X₁)‖` are at most `exp(‖ρ X₂‖ + ‖ρ X₃‖)`, hence
`‖ρ X₁‖ ≤ ‖ρ X₂‖ + ‖ρ X₃‖` (`norm_le_of_signed_exp_norm_le`). With the comparison constants,
`σ(x) ≤ D C (σ(x h) + σ(h))`, and `L = max 1 (D C)` works because
`1 + a + b ≤ (1 + a)(1 + b)` for `a, b ≥ 0`. If `𝔸` is trivial, `σ` vanishes and `L = 1`.

For `cartanLength_inv`, write `g = k exp X` with `k ∈ K` and `X ∈ 𝔭`; then
`g⁻¹ = exp(−X) k⁻¹`, so by `cartanLength_mul_exp_mul` both lengths are computed from
`X† X = (−X)† (−X)` (`cartanLength_cartanMap`). The left comparison is the right comparison
applied to `x⁻¹` and `h⁻¹`, with `cartanLength_inv`.
