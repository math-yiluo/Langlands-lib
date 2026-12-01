# Uniform decay of the stable part of a coefficient sequence

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.SpectralStablePartDecay`,
namespace `Langlands.HarishChandraSchwartz`. The module adds no definitions.

Setting: `T` is an endomorphism of a complex vector space `W`, `ℓ` is a linear form on
`W`, and a vector `y = y_w + y_s` splits into a part `y_w` killed by a product of factors
`T - μ` with `|μ| = 1` and a part `y_s` killed by a monic polynomial whose roots have norm
at most `r₀ < 1`. The main result bounds the coefficients `ℓ(Tⁿ y_s)` of the second part
by the coefficients `ℓ(Tʲ y)` of the whole vector over a finite window of exponents. The
constants depend only on a degree bound `D` and on `r₀`, not on `T`, `W` or `ℓ`.

## Results

- `norm_apply_aeval_prod_X_sub_C_le T ℓ x s`. Let `s` be a multiset of complex numbers of
  norm at most `1`. If `‖ℓ(T^{k+j} x)‖ ≤ M` for `j ≤ |s|`, then
  `‖ℓ(Tᵏ ∏_{μ ∈ s}(T - μ) x)‖ ≤ 2^{|s|} M`.
- `sum_range_half_pow_div_le hQ J`: `∑_{j < J} (1/2)^{⌊j/Q⌋} ≤ 2Q` for `Q ≥ 1`.
- `norm_le_of_forwardDifference_le`. Let `t, v : ℕ → ℂ` and `|μ| = 1` with
  `v(k) = t(k+1) - μ t(k)` for all `k`, `t(k) → 0`, and `|v(k)| ≤ B (1/2)^{⌊k/Q⌋}`. Then
  `|t(k)| ≤ 2 Q B (1/2)^{⌊k/Q⌋}` for every `k`.
- `norm_apply_le_of_aeval_prod_X_sub_C_le T ℓ K hK hdec hQ s`. Let `K` be a `T`-stable
  subspace on which every sequence `ℓ(Tᵏ x)` tends to `0`, and let `s` be a multiset of
  complex numbers of norm one. If `x ∈ K` and
  `‖ℓ(Tᵏ ∏_{μ ∈ s}(T - μ) x)‖ ≤ B (1/2)^{⌊k/Q⌋}` for all `k`, then
  `‖ℓ(Tᵏ x)‖ ≤ (2Q)^{|s|} B (1/2)^{⌊k/Q⌋}` for all `k`.
- `exists_stablePart_decay D hr0 hr` (main result). Given `D` and `0 ≤ r₀ < 1` there is
  `Q ≥ 1` with the following property. Let `s_w` be a multiset of at most `D` complex
  numbers of norm one and `p_s` a monic polynomial of degree at most `D` whose roots have
  norm at most `r₀`. Let `y_w, y_s ∈ W` with `∏_{μ ∈ s_w}(T - μ) y_w = 0` and
  `p_s(T) y_s = 0`. If `‖ℓ(Tʲ (y_w + y_s))‖ ≤ M` for `j < Q (D + 1) + D`, then for every `n`

  `‖ℓ(Tⁿ y_s)‖ ≤ (2Q)^D · 2^D · 2^D · M · (1/2)^{⌊n/Q⌋}`.

## Proofs

`norm_apply_aeval_prod_X_sub_C_le` is an induction on `s`. Applying one more factor
`T - μ` to `z` gives `ℓ(T^{k+1} z) - μ ℓ(Tᵏ z)`. Since `|μ| ≤ 1`, the window bound at most
doubles.

`norm_le_of_forwardDifference_le`. From `μ t(i) = t(i+1) - v(i)` and `|μ| = 1` one gets
`|t(i)| ≤ |t(i+1)| + |v(i)|`. By induction, `|t(k)| ≤ |t(k+J)| + ∑_{j<J} |v(k+j)|` for every
`J`. The sum is at most `B (1/2)^{⌊k/Q⌋} ∑_{j<J} (1/2)^{⌊j/Q⌋}`, because
`⌊k/Q⌋ + ⌊j/Q⌋ ≤ ⌊(k+j)/Q⌋`. By `sum_range_half_pow_div_le` it is at most
`2 Q B (1/2)^{⌊k/Q⌋}`. Letting `J → ∞` and using `t → 0` gives the bound.

`norm_apply_le_of_aeval_prod_X_sub_C_le` is an induction on `s`. For `s = μ ::ₘ s'`, put
`x' = T x - μ x`, which lies in `K`. The induction hypothesis bounds `ℓ(Tᵏ x')`. The
previous lemma, applied to `t(k) = ℓ(Tᵏ x)` and `v(k) = ℓ(Tᵏ x')`, multiplies the bound by
`2Q`.

`exists_stablePart_decay`. `Q` is the integer that `exists_pow_decay_of_roots_le`
(module `SpectralRecurrenceDecay`) gives for degree `D` and root bound `r₀`. The proof pads
`p_s` to the monic polynomial `p' = X^{D - deg p_s} p_s` of degree exactly `D`; its roots
are those of `p_s` together with `0`, so they still have norm at most `r₀`. Let `K` be the
kernel of `p'(T)`. It is `T`-stable and contains `y_s`. By `exists_pow_decay_of_roots_le`,
every sequence `ℓ(Tᵏ x)` with `x ∈ K` decays geometrically, so it tends to `0`. Put
`p_w = ∏_{μ ∈ s_w}(X - μ)` and `x' = p_w(T) y_s`. Then `x' ∈ K` and, since
`p_w(T) y_w = 0`, also `x' = p_w(T)(y_w + y_s)`. By `norm_apply_aeval_prod_X_sub_C_le`, the
window bound for `y_w + y_s` gives `‖ℓ(Tᵐ x')‖ ≤ 2^D M` for `m < Q (D + 1)`. Then
`exists_pow_decay_of_roots_le` gives `‖ℓ(Tᵏ x')‖ ≤ 2^D 2^D M (1/2)^{⌊k/Q⌋}`.
Finally `norm_apply_le_of_aeval_prod_X_sub_C_le`, applied with `s = s_w`, removes the
unitary factors at the cost of `(2Q)^{|s_w|} ≤ (2Q)^D`.

## Provenance

Internal. The results are elementary linear algebra. They serve the proof of
Waldspurger's bound (4) in the proof of Proposition VI.4.1 (J.-L. Waldspurger, La formule
de Plancherel pour les groupes p-adiques, d'après Harish-Chandra, J. Inst. Math. Jussieu
2 (2003), 235–333, p. 308). There the positive part of a constant term is the component on
the exponents of modulus `< 1` (§VI.2, p. 299), and it decays geometrically. Here
`ℓ(Tⁿ y_s)` plays the role of that component, and its geometric decay is bounded uniformly
by finitely many coefficients of the whole vector.
