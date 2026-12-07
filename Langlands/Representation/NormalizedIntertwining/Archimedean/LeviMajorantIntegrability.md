# Integrability of the block Levi majorant along intertwining integrals

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.LeviMajorantIntegrability`.

Let `F` be `ℝ` or `ℂ` with its Borel σ-algebra, `μ` an additive Haar measure on `F`, `B` a block
shape of `N` and `σ` a permutation of its blocks. Write `w_σ = weylRepresentative F B σ` and
`n(x) = inversionRadical F B σ x` for `x` in the coordinates `InversionCoordinates B σ → F` of
`N_σ`, the coordinates carrying the product measure of `μ`. The hypothesis
`IntertwiningMajorantIntegrabilityFor F` asserts the following. For each growth exponent `c₀`
there is `c` such that every continuous `Φ` with
`|Φ(m u k)| ≤ ∏_i ‖det m_i‖_F^{λ_i + ρ^B_i} ‖m‖_H^{c₀}` has integrable intertwining integrand
`x ↦ Φ(w_σ⁻¹ n(x) g)`, once `λ_i − λ_j > c` on the inversions of `σ`.

The module `LeviMajorantBound` bounds the block Levi majorant
`G_D = leviSupMajorant F B D f` of a `K`-finite vector `f` of a principal series on the singleton
shape with parameter `singletonParameter B s` (`s̃_l = s_{block(l)}`). The bound is
`C ∏_i ‖det m_i‖_F^{Re s_i + ρ^B_i} ‖m‖_H^{2|D| + c₂}`, with `c₂` independent of `D`, `s`
and `f`. This module combines the two results.

## Main statements

- `exists_integrable_leviSupMajorant hS μ B σ χ hχ1 hχ hgrowth L`. Assume
  `IntertwiningMajorantIntegrabilityFor F` and inducing characters `χ_l` of the singleton blocks
  as in `exists_leviSupMajorant_le`, and let `L` be a natural number. Then there is `c` with the
  following property. Let `s` satisfy `Re s_i − Re s_j > c` for `(i, j)` in the inversions of
  `σ`, and let `f ∈ inducedKFinite π (singletonParameter B s)`. Then for every word `D` of length
  at most `L` in the directions of the compact block Levi and every `g`, the function
  `x ↦ G_D(w_σ⁻¹ n(x) g)` is integrable.

## Proof

Take `c₂` from `exists_leviSupMajorant_le` and `c` from the hypothesis with `c₀ = 2L + c₂`.
Given `s`, `f` and `D`, let `C ≥ 0` be the constant of `exists_leviSupMajorant_le`. Since the
height is at least `1` and `2|D| + c₂ ≤ 2L + c₂`, we get
`G_D(m u k) ≤ C P` with `P = ∏_i ‖det m_i‖_F^{Re s_i + ρ^B_i} ‖m‖_H^{2L + c₂} ≥ 0`. Set
`Φ = (C + 1)⁻¹ G_D`. Then `Φ` is continuous (`continuous_leviSupMajorant`) and nonnegative
(`leviSupMajorant_nonneg`), and `Φ ≤ (C + 1)⁻¹ C P ≤ P` on `m u k`. The hypothesis with
`λ_i = Re s_i` makes `x ↦ Φ(w_σ⁻¹ n(x) g)` integrable, and multiplying by `C + 1` gives the
integrability of `x ↦ G_D(w_σ⁻¹ n(x) g)`.
