# Uniform decay of the positive part of a two-operator coefficient sequence

Module `Langlands.HarmonicAnalysis.HarishChandraSchwartz.SpectralPositivePartDecay`,
namespace `Langlands.HarishChandraSchwartz`. The module adds no definitions.

Setting: `T₁, T₂` are endomorphisms of a complex space `W` of dimension at most `D`, and
`c₀ > 0`. The eigenvalues of `T₁` have modulus at most `c₀`. The eigenvalues of `T₂` have
modulus at most `c₀`, and those of modulus `< c₀` have modulus at most `c₀ r₀` for a fixed
`0 ≤ r₀ < 1`. A function `s` on `ℤ` agrees with `k ↦ c₀⁻ᵏ ℓ(T₂ᵏ T₁ⁿ x)` for large `k`. The
main result bounds the positive part of `s` at `n` (`positivePart`, module
`RationalOrbitPositiveConstantTerm`) by `K M c₀ⁿ rⁿ` with `r < 1`. Here `M` bounds the
normalized coefficients on a finite window, and the constants `J`, `K`, `r` depend only on `D`
and `r₀`. The two operators need not commute.

## Results

- `hasEigenvalue_mul_of_hasEigenvalue_inv_smul hc h`: if `μ` is an eigenvalue of `c⁻¹ T`
  (`c ≠ 0`), then `c μ` is an eigenvalue of `T`.
- `inv_smul_pow_apply T c k x`: `(c⁻¹ T)ᵏ x = (cᵏ)⁻¹ Tᵏ x`.
- `norm_le_inv_of_hasEigenvalue_inv_smul hc hρ hT h`: if every eigenvalue of `T` has modulus
  at most `c`, then every eigenvalue of `(c ρ)⁻¹ T` has modulus at most `ρ⁻¹` (`c, ρ > 0`).
- `pow_mul_half_pow_div_le hρ1 hQ hρQ n`: if `ρ ≥ 1` and `ρ^{2Q} = 2`, then
  `ρⁿ (1/2)^{⌊n/Q⌋} ≤ 2 ρ^{-n}`.
- `two_rpow_inv_pow Q hQ`: `(2^{1/(2Q)})^{2Q} = 2` for `Q ≥ 1`.
- `exists_positivePart_pow_decay D hr0 hr` (main result). Given `D` and `0 ≤ r₀ < 1` there
  are `J ∈ ℕ`, `K ∈ ℝ` and `0 ≤ r < 1` with the following property. Let `W` be
  finite-dimensional of dimension at most `D`, `T₁, T₂`, `c₀` as in the setting, `ℓ` a linear
  form, `x ∈ W`, and `M` with `‖ℓ(T₂ᵏ T₁ʲ x)‖ ≤ M c₀^{j+k}` for all `j, k < J`. Let `n ≥ D`
  and let `s` be a function on `ℤ`, right finite for the translations of `ℤ`, with
  `s(k) = (c₀ᵏ)⁻¹ ℓ(T₂ᵏ T₁ⁿ x)` for all natural `k ≥ k₀`. Then

  `‖positivePart (MonoidHom.id _) s (ofAdd n)‖ ≤ K M c₀ⁿ rⁿ`.

## Proof of the main result

Let `Q` be given by `exists_stablePart_decay D` for the root bound `r₀` (module
`SpectralStablePartDecay`). Put `ρ = 2^{1/(2Q)} > 1`, so that `ρ^{2Q} = 2`. Let `Q'` be given
by `exists_pow_decay_of_eigenvalue_le D` for the eigenvalue bound `ρ⁻¹ < 1` (module
`SpectralRecurrenceDecay`). The constants are `J = Q (D + 1) + D + Q' (D + 1)`,
`K = 2 (2Q)^D 8^D` and `r = ρ⁻¹`.

Put `T' = c₀⁻¹ T₂` and `y = T₁ⁿ x`, so that `s(k) = ℓ(T'ᵏ y)` for `k ≥ k₀`. The eigenvalues of
`T'` have modulus at most `1`, and at most `r₀` when their modulus is `< 1`. By
`exists_positivePart_eq_of_tail` (module `SpectralPositivePartIdentification`) there is a
splitting `y = y_w + y_s`, along the roots of the characteristic polynomial of `T'` of modulus
`1` and of modulus `≠ 1`, such that the positive part of `s` at `n` equals `ℓ(T'ⁿ y_s)`, since
`n ≥ D ≥ dim W`.

Window bound. The operator `(c₀ ρ)⁻¹ T₁` has eigenvalues of modulus at most `ρ⁻¹`. For each
`j < Q (D + 1) + D` the functional `ℓ ∘ T₂ʲ` and the window hypothesis give
`‖ℓ(T₂ʲ ((c₀ ρ)⁻¹ T₁)ᵐ x)‖ ≤ M c₀ʲ` for `m < Q' (D + 1)`. So
`exists_pow_decay_of_eigenvalue_le` gives `‖ℓ(T₂ʲ T₁ⁿ x)‖ ≤ (c₀ ρ)ⁿ 2^D M c₀ʲ`, that is
`‖ℓ(T'ʲ y)‖ ≤ 2^D M (c₀ ρ)ⁿ` for `j < Q (D + 1) + D`.

Decay. `exists_stablePart_decay` applies to `T'`, the multiset of roots of modulus `1` and the
product of the factors `X - z` over the roots of modulus `≠ 1`. That product is monic of degree
at most `D`, and its roots have modulus at most `r₀`. It gives
`‖ℓ(T'ⁿ y_s)‖ ≤ (2Q)^D 8^D M c₀ⁿ ρⁿ (1/2)^{⌊n/Q⌋}`. By `pow_mul_half_pow_div_le`,
`ρⁿ (1/2)^{⌊n/Q⌋} ≤ 2 ρ^{-n}`, which gives the bound `K M c₀ⁿ rⁿ`.

## Provenance

Internal. This is a spectral substitute for the estimate (4) in the proof of Proposition
VI.4.1 of J.-L. Waldspurger, La formule de Plancherel pour les groupes p-adiques, d'après
Harish-Chandra, J. Inst. Math. Jussieu 2 (2003), 235–333, p. 308. There the positive part
`φ⁺ = φ - φʷ` of §VI.2 (p. 299) of a constant term decays like `δ^{1/2}(aⁿ)` times a
geometric factor. In the application, `T₁` and `T₂` are the compressions of a contracting
central element on the fixed vectors of the two factors of an induced representation, `c₀` is
the square root of the modulus at that element, and the window constant `M` is uniform on a
compact orbit.
