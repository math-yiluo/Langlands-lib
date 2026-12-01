import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SpectralStablePartDecay
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SpectralPositivePartIdentification

/-! # Uniform decay of the positive part of a two-operator coefficient sequence

Let `T₁, T₂` be endomorphisms of a complex space of dimension at most `D` whose eigenvalues have
modulus at most `c₀`, and suppose that the eigenvalues of `T₂` of modulus `< c₀` have modulus at
most `c₀ r₀` for a fixed `r₀ < 1`. Let `s` be a translation-finite function on `ℤ` that equals
`k ↦ c₀⁻ᵏ ℓ(T₂ᵏ T₁ⁿ x)` on a right half-line. This module proves that the positive part of `s` at
`n` is at most `K M c₀ⁿ rⁿ` for `n ≥ D`, where `M` bounds `c₀^{-(j+k)} ℓ(T₂ᵏ T₁ʲ x)` on a finite
window of exponents, and `J`, `K` and `r < 1` depend only on `D` and `r₀`
(`exists_positivePart_pow_decay`).
-/

noncomputable section

open Polynomial

namespace Langlands.HarishChandraSchwartz

universe v

section Scaling

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- An eigenvalue `μ` of `c⁻¹ T` gives the eigenvalue `c μ` of `T`. -/
theorem hasEigenvalue_mul_of_hasEigenvalue_inv_smul {T : Module.End ℂ W} {c μ : ℂ} (hc : c ≠ 0)
    (h : (c⁻¹ • T).HasEigenvalue μ) : T.HasEigenvalue (c * μ) := by
  obtain ⟨y, hy⟩ := h.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hy
  have hTy : T y = (c * μ) • y := by
    have h := congrArg (fun u => c • u) hy.1
    simp only [LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hc, one_smul] at h
    exact h
  exact Module.End.hasEigenvalue_of_hasEigenvector
    (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hTy, hy.2⟩)

theorem inv_smul_pow_apply (T : Module.End ℂ W) (c : ℂ) (k : ℕ) (x : W) :
    ((c⁻¹ • T) ^ k) x = (c ^ k)⁻¹ • (T ^ k) x := by
  rw [_root_.smul_pow, LinearMap.smul_apply, inv_pow]

/-- If the eigenvalues of `T` have modulus at most `c`, then those of `(c ρ)⁻¹ T` have modulus
at most `ρ⁻¹`. -/
theorem norm_le_inv_of_hasEigenvalue_inv_smul {T : Module.End ℂ W} {c ρ : ℝ} (hc : 0 < c)
    (hρ : 0 < ρ) (hT : ∀ μ, T.HasEigenvalue μ → ‖μ‖ ≤ c) {μ : ℂ}
    (h : (((c * ρ : ℝ) : ℂ)⁻¹ • T).HasEigenvalue μ) : ‖μ‖ ≤ ρ⁻¹ := by
  have hcρ : (0 : ℝ) < c * ρ := mul_pos hc hρ
  have hE := hT _ (hasEigenvalue_mul_of_hasEigenvalue_inv_smul (by exact_mod_cast hcρ.ne') h)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcρ.le] at hE
  calc ‖μ‖ = (c * ρ)⁻¹ * (c * ρ * ‖μ‖) := by
        rw [← mul_assoc, inv_mul_cancel₀ hcρ.ne', one_mul]
    _ ≤ (c * ρ)⁻¹ * c := mul_le_mul_of_nonneg_left hE (inv_nonneg.2 hcρ.le)
    _ = ρ⁻¹ := by rw [mul_inv, mul_comm c⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

end Scaling

/-- With `ρ^{2Q} = 2` and `ρ ≥ 1`, `ρⁿ (1/2)^{⌊n/Q⌋} ≤ 2 (ρ⁻¹)ⁿ`. -/
theorem pow_mul_half_pow_div_le {ρ : ℝ} (hρ1 : 1 ≤ ρ) {Q : ℕ} (hQ : 1 ≤ Q)
    (hρQ : ρ ^ (2 * Q) = 2) (n : ℕ) : ρ ^ n * (1 / 2) ^ (n / Q) ≤ 2 * ρ⁻¹ ^ n := by
  have hρ0 : 0 < ρ := by linarith
  have key : ρ ^ (2 * n) * (1 / 2) ^ (n / Q) ≤ 2 := by
    have hdm := Nat.div_add_mod n Q
    have hmod : n % Q < Q := Nat.mod_lt _ (by omega)
    have e : 2 * n = 2 * (n % Q) + 2 * Q * (n / Q) := by
      rw [mul_assoc, ← mul_add, add_comm, hdm]
    calc ρ ^ (2 * n) * (1 / 2) ^ (n / Q)
        = ρ ^ (2 * (n % Q)) * ((ρ ^ (2 * Q)) ^ (n / Q) * (1 / 2) ^ (n / Q)) := by
          rw [e, pow_add, pow_mul]; ring
      _ = ρ ^ (2 * (n % Q)) := by rw [hρQ, ← mul_pow]; norm_num
      _ ≤ ρ ^ (2 * Q) := pow_le_pow_right₀ hρ1 (by omega)
      _ = 2 := hρQ
  calc ρ ^ n * (1 / 2) ^ (n / Q) = (ρ ^ (2 * n) * (1 / 2) ^ (n / Q)) * ρ⁻¹ ^ n := by
        rw [inv_pow, two_mul, pow_add]
        field_simp
    _ ≤ 2 * ρ⁻¹ ^ n := mul_le_mul_of_nonneg_right key (by positivity)

/-- The number `ρ = 2^{1/(2Q)}` satisfies `ρ^{2Q} = 2`. -/
theorem two_rpow_inv_pow (Q : ℕ) (hQ : 1 ≤ Q) :
    ((2 : ℝ) ^ ((1 : ℝ) / (2 * Q))) ^ (2 * Q) = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  have hQ0 : (Q : ℝ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have : (1 : ℝ) / (2 * Q) * ((2 * Q : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp
  rw [this, Real.rpow_one]

/-- **Uniform decay of the positive part.** Given `D` and `0 ≤ r₀ < 1` there are a window
length `J`, a constant `K` and `0 ≤ r < 1` with the following property. Let `T₁, T₂` be
endomorphisms of a space `W` of dimension at most `D` and `c₀ > 0`, such that every eigenvalue
of `T₁` has modulus at most `c₀`, and every eigenvalue `μ` of `T₂` has `|μ| ≤ c₀`, with
`|μ| ≤ c₀ r₀` when `|μ| < c₀`. Let `ℓ` be a linear form, `x ∈ W` and `M` a bound for
`c₀^{-(j+k)} |ℓ(T₂ᵏ T₁ʲ x)|` over `j, k < J`. If `n ≥ D` and `s` is a right-finite function on
`ℤ` with `s(k) = c₀⁻ᵏ ℓ(T₂ᵏ T₁ⁿ x)` for all large `k`, then the positive part of `s` at `n` has
modulus at most `K M c₀ⁿ rⁿ`. -/
theorem exists_positivePart_pow_decay (D : ℕ) {r₀ : ℝ} (hr0 : 0 ≤ r₀) (hr : r₀ < 1) :
    ∃ (J : ℕ) (K r : ℝ), 0 ≤ r ∧ r < 1 ∧
    ∀ {W : Type v} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (T₁ T₂ : Module.End ℂ W), Module.finrank ℂ W ≤ D → ∀ c₀ : ℝ, 0 < c₀ →
      (∀ μ, T₁.HasEigenvalue μ → ‖μ‖ ≤ c₀) →
      (∀ μ, T₂.HasEigenvalue μ → ‖μ‖ ≤ c₀ ∧ (‖μ‖ < c₀ → ‖μ‖ ≤ c₀ * r₀)) →
      ∀ (ℓ : W →ₗ[ℂ] ℂ) (x : W) (M : ℝ),
      (∀ j < J, ∀ k < J, ‖ℓ ((T₂ ^ k) ((T₁ ^ j) x))‖ ≤ M * c₀ ^ (j + k)) →
      ∀ n : ℕ, D ≤ n → ∀ s : Multiplicative ℤ → ℂ,
      IsRightFinite (MonoidHom.id (Multiplicative ℤ)).range s → ∀ k₀ : ℕ,
      (∀ k : ℕ, k₀ ≤ k → s (Multiplicative.ofAdd (k : ℤ)) =
        ((c₀ : ℂ) ^ k)⁻¹ * ℓ ((T₂ ^ k) ((T₁ ^ n) x))) →
      ‖positivePart (MonoidHom.id (Multiplicative ℤ)) s (Multiplicative.ofAdd (n : ℤ))‖ ≤
        K * M * c₀ ^ n * r ^ n := by
  obtain ⟨Q, hQ1, hQ⟩ := exists_stablePart_decay.{v} D hr0 hr
  set ρ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / (2 * Q)) with hρ
  have hρ1 : 1 < ρ := Real.one_lt_rpow (by norm_num) (by positivity)
  have hρ0 : 0 < ρ := by linarith
  have hρQ : ρ ^ (2 * Q) = 2 := two_rpow_inv_pow Q hQ1
  obtain ⟨Q', hQ'1, hQ'⟩ :=
    exists_pow_decay_of_eigenvalue_le.{v} D (inv_nonneg.2 hρ0.le) (inv_lt_one_of_one_lt₀ hρ1)
  refine ⟨Q * (D + 1) + D + Q' * (D + 1), 2 * ((2 * Q) ^ D * 8 ^ D), ρ⁻¹,
    inv_nonneg.2 hρ0.le, inv_lt_one_of_one_lt₀ hρ1, ?_⟩
  intro W _ _ _ T₁ T₂ hD c₀ hc₀ h1 h2 ℓ x M hM n hn s hs k₀ htail
  have hQD : 0 < Q * (D + 1) := Nat.mul_pos hQ1 (Nat.succ_pos D)
  have hM0 : 0 ≤ M := by
    have h := hM 0 (by omega) 0 (by omega)
    simp only [zero_add, pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hc0 : (c₀ : ℂ) ≠ 0 := by exact_mod_cast hc₀.ne'
  set T' : Module.End ℂ W := (c₀ : ℂ)⁻¹ • T₂ with hT'
  set y := (T₁ ^ n) x with hy
  have htail' : ∀ k : ℕ, k₀ ≤ k → s (Multiplicative.ofAdd (k : ℤ)) = ℓ ((T' ^ k) y) := by
    intro k hk
    rw [htail k hk, hT', inv_smul_pow_apply, map_smul, smul_eq_mul]
  obtain ⟨yw, ys, hyy, hyw, hys, hpos⟩ := exists_positivePart_eq_of_tail T' ℓ y hs k₀ htail'
  rw [hpos n (hD.trans hn)]
  -- the eigenvalues of `T' = c₀⁻¹ T₂`
  have hT'eig : ∀ μ, T'.HasEigenvalue μ → ‖μ‖ ≤ 1 ∧ (‖μ‖ < 1 → ‖μ‖ ≤ r₀) := by
    intro μ hμ
    have hE := h2 _ (hasEigenvalue_mul_of_hasEigenvalue_inv_smul hc0 hμ)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc₀.le] at hE
    refine ⟨le_of_mul_le_mul_left (by rw [mul_one]; exact hE.1) hc₀, fun hlt => ?_⟩
    exact le_of_mul_le_mul_left (hE.2 (mul_lt_of_lt_one_right hc₀ hlt)) hc₀
  have hroot : ∀ z ∈ T'.charpoly.roots, T'.HasEigenvalue z := fun z hz =>
    (Module.End.hasEigenvalue_iff_isRoot_charpoly T' z).2 (isRoot_of_mem_roots hz)
  have hcardroots : Multiset.card T'.charpoly.roots ≤ D :=
    (card_roots' _).trans ((LinearMap.charpoly_natDegree T').le.trans hD)
  -- the window of `ℓ(T'ʲ y)`, from the decay of `(c₀ ρ)⁻¹ T₁`
  have hcρ : (0 : ℝ) < c₀ * ρ := mul_pos hc₀ hρ0
  have hcρ' : ((c₀ * ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hcρ.ne'
  set T₁' : Module.End ℂ W := ((c₀ * ρ : ℝ) : ℂ)⁻¹ • T₁ with hT₁'
  have hT₁'eig : ∀ μ, T₁'.HasEigenvalue μ → ‖μ‖ ≤ ρ⁻¹ := fun μ hμ =>
    norm_le_inv_of_hasEigenvalue_inv_smul hc₀ hρ0 h1 hμ
  have hT₂T₁ : ∀ j < Q * (D + 1) + D, ‖ℓ ((T₂ ^ j) y)‖ ≤ (c₀ * ρ) ^ n * (2 ^ D * M * c₀ ^ j) := by
    intro j hj
    have hwin : ∀ m < Q' * (D + 1), ‖(ℓ ∘ₗ (T₂ ^ j)) ((T₁' ^ m) x)‖ ≤ M * c₀ ^ j := by
      intro m hm
      rw [LinearMap.comp_apply, hT₁', inv_smul_pow_apply, map_smul, map_smul, smul_eq_mul,
        norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hcρ.le]
      calc ((c₀ * ρ) ^ m)⁻¹ * ‖ℓ ((T₂ ^ j) ((T₁ ^ m) x))‖
          ≤ ((c₀ * ρ) ^ m)⁻¹ * (M * c₀ ^ (m + j)) :=
            mul_le_mul_of_nonneg_left (hM m (by omega) j (by omega)) (by positivity)
        _ = M * c₀ ^ j * (ρ ^ m)⁻¹ := by
            rw [mul_pow, pow_add]
            field_simp
        _ ≤ M * c₀ ^ j * 1 :=
            mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ (one_le_pow₀ hρ1.le))
              (mul_nonneg hM0 (by positivity))
        _ = M * c₀ ^ j := mul_one _
    have hdec := hQ' T₁' hD hT₁'eig (ℓ ∘ₗ (T₂ ^ j)) x (M * c₀ ^ j) hwin n
    rw [LinearMap.comp_apply, hT₁', inv_smul_pow_apply, map_smul, map_smul, smul_eq_mul,
      norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hcρ.le] at hdec
    have hpow : 0 < (c₀ * ρ) ^ n := by positivity
    rw [inv_mul_le_iff₀ hpow] at hdec
    refine hdec.trans (mul_le_mul_of_nonneg_left ?_ hpow.le)
    calc 2 ^ D * (M * c₀ ^ j) * (1 / 2 : ℝ) ^ (n / Q')
        ≤ 2 ^ D * (M * c₀ ^ j) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (by norm_num) (by norm_num))
            (mul_nonneg (by positivity) (mul_nonneg hM0 (by positivity)))
      _ = 2 ^ D * M * c₀ ^ j := by ring
  have hwinT' : ∀ j < Q * (D + 1) + D, ‖ℓ ((T' ^ j) (yw + ys))‖ ≤ 2 ^ D * M * (c₀ * ρ) ^ n := by
    intro j hj
    rw [← hyy, hT', inv_smul_pow_apply, map_smul, smul_eq_mul, norm_mul, norm_inv, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hc₀.le, inv_mul_le_iff₀ (by positivity)]
    calc ‖ℓ ((T₂ ^ j) y)‖ ≤ (c₀ * ρ) ^ n * (2 ^ D * M * c₀ ^ j) := hT₂T₁ j hj
      _ = c₀ ^ j * (2 ^ D * M * (c₀ * ρ) ^ n) := by ring
  -- the stable part decays
  have hsd := hQ T' ℓ (T'.charpoly.roots.filter fun z => ‖z‖ = 1)
    ((T'.charpoly.roots.filter fun z => ‖z‖ ≠ 1).map fun z => X - C z).prod
    ((Multiset.card_le_card (Multiset.filter_le _ _)).trans hcardroots)
    (fun μ hμ => (Multiset.mem_filter.1 hμ).2)
    (monic_multiset_prod_of_monic _ _ fun z _ => monic_X_sub_C z)
    (by
      rw [natDegree_multiset_prod_X_sub_C_eq_card]
      exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans hcardroots)
    (by
      intro z hz
      rw [roots_multiset_prod_X_sub_C] at hz
      obtain ⟨hz, hz1⟩ := Multiset.mem_filter.1 hz
      have hE := hT'eig z (hroot z hz)
      exact hE.2 (lt_of_le_of_ne hE.1 hz1))
    yw ys hyw hys _ hwinT' n
  have hK : 0 ≤ (2 * (Q : ℝ)) ^ D * 8 ^ D * M * c₀ ^ n :=
    mul_nonneg (mul_nonneg (by positivity) hM0) (by positivity)
  calc ‖ℓ ((T' ^ n) ys)‖
      ≤ (2 * Q) ^ D * (2 ^ D * (2 ^ D * (2 ^ D * M * (c₀ * ρ) ^ n))) * (1 / 2) ^ (n / Q) := hsd
    _ = (2 * Q) ^ D * 8 ^ D * M * c₀ ^ n * (ρ ^ n * (1 / 2) ^ (n / Q)) := by
        rw [mul_pow, show (8 : ℝ) ^ D = 2 ^ D * 2 ^ D * 2 ^ D by
          rw [← mul_pow, ← mul_pow]; norm_num]
        ring
    _ ≤ (2 * Q) ^ D * 8 ^ D * M * c₀ ^ n * (2 * ρ⁻¹ ^ n) :=
        mul_le_mul_of_nonneg_left (pow_mul_half_pow_div_le hρ1.le hQ1 hρQ n) hK
    _ = 2 * ((2 * Q) ^ D * 8 ^ D) * M * c₀ ^ n * ρ⁻¹ ^ n := by ring

end Langlands.HarishChandraSchwartz
