# Limits of compact extensions along the flow `b_t k b_t⁻¹`

Let `R` be a linear real reductive group with maximal compact subgroup `K`, `P` a parabolic pair
with inducing subgroup `S = Z_G(A) N`, zero Levi subgroup `M`, half-sum of positive roots `ρ`
and `𝔞`-height `H(g)` (`ParabolicPair.iwasawaHeight`), and `σ` a Hilbert representation of `M`.
For an exponent `λ`, `π_λ = ParabolicPair.inducingRep σ λ` is the representation
`m a n ↦ e^{(λ+ρ)(log a)} σ(m)` of `S`, and for `χ : K → E` covariant
(`χ(k m) = σ(m)⁻¹ χ(k)` on `K ∩ M`, `ParabolicPair.IsCompactCovariant`) the compact extension
`F = ParabolicPair.compactExtension σ λ χ` is the function on `G` with `F(k s) = π_λ(s)⁻¹ χ(k)`.

Fix `μ = -Re λ - ρ` with trace dual `H_μ` in the open positive chamber, `b_t = exp(t H_μ)`,
and the opposite cell `N̄ S` (`ParabolicPair.oppositeCell`).

## Definition

`ParabolicPair.oppositeLimit σ λ w g` is `π_λ(s)⁻¹ w` if `g = n s ∈ N̄ S` (for a chosen
factorization) and `0` off `N̄ S`.

## Results

- `HilbertRepresentation.IsUnitary.norm_action`: a unitary representation preserves norms.
- `ParabolicPair.norm_compactExtension` (unitary `σ`):
  `‖F(g)‖ = e^{-Re λ(H(g)) - ρ(H(g))} ‖χ(κ(g))‖ = e^{μ(H(g))} ‖χ(κ(g))‖`, with `κ(g)` the chosen
  `K`-factor of `g`.
- `ParabolicPair.inducingRep_conj_splitPartExp`: `π_λ(a s a⁻¹) = π_λ(s)` for `a = exp X`,
  `X ∈ 𝔞`.
- `ParabolicPair.compactExtension_splitFlow_mul`:
  `F(b_t n s b_t⁻¹) = π_λ(s)⁻¹ F(b_t n b_t⁻¹)` for `s ∈ S`.
- `ParabolicPair.norm_compactExtension_splitFlow_le` (minimal pair, unitary `σ`): if
  `‖χ‖ ≤ C` on `K`, then `‖F(b_t k b_t⁻¹)‖ ≤ C` for `k ∈ K`, `t ≥ 0`.
- `ParabolicPair.tendsto_compactExtension_splitFlow_of_not_mem` (inner type, minimal pair,
  unitary `σ`): for `k ∈ K \ N̄ S`, `F(b_m k b_m⁻¹) → 0` as `m → ∞` in `ℕ`.
- `ParabolicPair.tendsto_compactExtension_splitFlow_of_mem` (continuous `χ`): for `n ∈ N̄` and
  `s ∈ S`, `F(b_m n s b_m⁻¹) → π_λ(s)⁻¹ χ(1)`.
- `ParabolicPair.tendsto_compactExtension_splitFlow`: for every `k ∈ K`,
  `F(b_m k b_m⁻¹) → oppositeLimit σ λ (χ 1) k`.
- `ParabolicPair.norm_oppositeLimit_le`: `‖oppositeLimit σ λ (χ 1) k‖ ≤ C` on `K`.
- `ParabolicPair.splitFlow_mul_of_mem_leviSubgroup`: `b_t g z b_t⁻¹ = (b_t g b_t⁻¹) z` for `z` in
  the Levi subgroup.
- `ParabolicPair.isCompactCovariant_oppositeLimit`: `k ↦ oppositeLimit σ λ (χ 1) k` is
  covariant on `K`.

## Proofs

The norm formula is the definition of the compact extension with the unitarity of `σ` and the
absolute value `|e^{(λ+ρ)(H)}| = e^{Re λ(H) + ρ(H)}`. Boundedness: for `k ∈ K` and `t ≥ 0`,
`μ(H(b_t k b_t⁻¹)) ≤ 0` (`ParabolicPair.iwasawaHeight_splitFlow_compact_nonpos`), so the
exponential factor is at most `1`. Off the opposite cell,
`μ(H(b_m k b_m⁻¹)) ≤ -(δ₀/2) m` (`ParabolicPair.exists_iwasawaHeight_splitFlow_le`), so the norm
is at most `C e^{-(δ₀/2) m} → 0`. On the opposite cell, `b_m n s b_m⁻¹ = (b_m n b_m⁻¹)(b_m s b_m⁻¹)`,
`π_λ(b_m s b_m⁻¹) = π_λ(s)`, `b_m n b_m⁻¹ → 1`
(`ParabolicPair.tendsto_splitFlow_of_mem_oppositeNilradicalSubgroup`), and `F` is continuous
(`ParabolicPair.continuous_compactExtension`) with `F(1) = χ(1)`. The combined limit holds for
the chosen factorization of `k`, which is the one in the definition of `oppositeLimit`. The bound
passes to the limit. Covariance: for `m ∈ K ∩ M`, `b_t k m b_t⁻¹ = (b_t k b_t⁻¹) m` since `M`
commutes with `A`, so `F(b_t k m b_t⁻¹) = σ(m)⁻¹ F(b_t k b_t⁻¹)`; uniqueness of limits gives
the covariance of the limit.

## Source

In Wallach, *Real Reductive Groups I* (1988), §5.3 (printed pp. 144–148), the leading term of
`a^{-(ν-ρ)} ⟨π(a) f, w⟩` along the positive chamber is the intertwining integral
`∫_{N̄} ⟨f(n̄), w⟩ dn̄` (Lemmas 5.3.1–5.3.3, Theorem 5.3.4). Here the corresponding limit is computed
pointwise on `K` in the compact picture: the limit function `oppositeLimit` is supported on the
opposite cell `K ∩ N̄ S`, the compact-picture counterpart of `N̄`.
