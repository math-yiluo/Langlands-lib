# Standard sections on the two-block Levi subgroup

Module `Langlands.Global.Factors.RealTwoBlockJacquetRestriction`, namespace
`Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock`. It states no `Prop`-valued
statement. `alpha g` is the logarithm of the diagonal of `bpart g` (`RealIwasawa.alpha`), and
`standardSection z φ` is the standard section of `RealGodementCompactProfile`. On `GL_n(ℝ)` the latter
is `standardSection z φ g = exp(Σ_i alpha(g)_i (z_i + (n-1)/2 - i)) · φ(kpart g)`
(`standardSection_eq'`, a restatement of `standardSection_eq`).

## Contents

- `abs_det_unitaryCompact`: orthogonal matrices have `|det| = 1`. `sum_alpha`:
  `Σ_i alpha(g)_i = log |det g|`.
- `alpha_leviEmbedding_mul_zero/one`, `alpha_leviPair_mul_zero/one`: on `diag(m₁, m₂) k` with `k`
  orthogonal, the toral coordinates are those of `m₁` on the first block and of `m₂` on the second.
- `halfModulusExp m₁ m₂ = exp((t+1)/2 · log|det m₁| - (r+1)/2 · log|det m₂|)`, and
  `halfModulusExp_eq`: it equals `√δ_P(diag(m₁, m₂))`.
- `sum_mul_add_shift`: an algebraic identity moving a constant out of the exponent.
- `standardSection_leviPair_mul`: for block exponents `ζ₁`, `ζ₂`,

  `standardSection (blockCat ζ₁ ζ₂) φ (diag(m₁, m₂) k) = √δ_P(m) · exp(Σ_a alpha(m₁)_a (ζ₁ a + r/2 - a)) · exp(Σ_b alpha(m₂)_b (ζ₂ b + t/2 - b)) · φ(diag(kpart m₁, kpart m₂) k)`.

  The `ρ`-shift of `GL_N` on the second block is `(N-1)/2 - (r+1) - b = t/2 - b - (r+1)/2`, and on the
  first block it is `(N-1)/2 - a = r/2 - a + (t+1)/2`. The two constant parts give the half modulus.

This is the restriction of a principal series of `GL_N` to the Levi subgroup, which is the
normalized induction in stages of Shahidi, *Whittaker models for real groups*, Duke Math. J. 47
(1980), p. 121 (PDF p. 23), proof of Lemma 3.1. The formalization is internal.
