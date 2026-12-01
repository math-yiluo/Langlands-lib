import Langlands.HarmonicAnalysis.HarishChandraSchwartz.PositivePartDecay
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-! # Uniform decay of coefficients of powers of operators with small eigenvalues -/

noncomputable section

open Polynomial

namespace Langlands.HarishChandraSchwartz

universe v

/-- A monic annihilator of fixed degree whose roots are uniformly small forces
geometric decay of every scalar sequence `ℓ (T ^ n x)`, with a constant depending
only on the degree and the root bound. -/
theorem exists_pow_decay_of_roots_le (d : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ {W : Type v} [AddCommGroup W] [Module ℂ W] (T : Module.End ℂ W)
      (ℓ : W →ₗ[ℂ] ℂ) (x : W) (p : ℂ[X]), p.Monic → p.natDegree = d →
      (∀ z ∈ p.roots, ‖z‖ ≤ θ) → aeval T p x = 0 →
      ∀ M : ℝ, (∀ m < Q * (d + 1), ‖ℓ ((T ^ m) x)‖ ≤ M) →
      ∀ n, ‖ℓ ((T ^ n) x)‖ ≤ 2 ^ d * M * (1 / 2) ^ (n / Q) := by
  obtain ⟨Q, hQ1, hQsmall⟩ := exists_pow_coeff_small d hθ0 hθ
  refine ⟨Q, hQ1, ?_⟩
  intro W _ _ T ℓ x p hpm hpd hroots hpx M hM n
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by positivity))
  set p' := rootPowerPolynomial p Q with hp'
  have hp'm : p'.Monic := rootPowerPolynomial_monic p Q
  have hp'd : p'.natDegree = d := by rw [hp', natDegree_rootPowerPolynomial, hpd]
  have hcoeff : ∀ k < d, ‖p'.coeff k‖ ≤ (1 / 2) ^ (d - k) / d := by
    intro k hk
    have h := norm_coeff_rootPowerPolynomial_le hθ0 hroots Q (k := k) (by rw [hpd]; exact hk.le)
    rw [hpd] at h
    exact h.trans (hQsmall (d - k) (by omega) (by omega))
  -- the annihilator of the `Q`-th power kills every vector `T ^ s x`
  have hann : ∀ s : ℕ, aeval (T ^ Q) p' ((T ^ s) x) = 0 := by
    intro s
    have h0 := aeval_rootPowerPolynomial_eq_zero T hpm Q hpx
    have hcomm : Commute (aeval (T ^ Q) p') (T ^ s) := by
      have e1 : aeval (T ^ Q) p' = aeval T (p'.comp (X ^ Q)) := by
        rw [aeval_comp, map_pow, aeval_X]
      have e2 : T ^ s = aeval T ((X : ℂ[X]) ^ s) := by rw [map_pow, aeval_X]
      rw [e1, e2]
      exact (Commute.all _ _).map (aeval T)
    rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, h0, map_zero]
  -- the recurrence along each residue class
  have hrec : ∀ (r j : ℕ), ℓ ((T ^ (r + Q * (j + d))) x) =
      -∑ k ∈ Finset.range d, p'.coeff k * ℓ ((T ^ (r + Q * (j + k))) x) := by
    intro r j
    have hlead : p'.coeff d = 1 := by rw [← hp'd]; exact hp'm.coeff_natDegree
    have h := congrArg ℓ (hann (r + Q * j))
    rw [aeval_eq_sum_range, map_zero, hp'd, Finset.sum_range_succ] at h
    simp only [LinearMap.add_apply, map_add, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul, hlead] at h
    have hpow : ∀ k : ℕ, ((T ^ Q) ^ k) ((T ^ (r + Q * j)) x) = (T ^ (r + Q * (j + k))) x := by
      intro k
      rw [← pow_mul, ← Module.End.mul_apply, ← pow_add]
      congr 2
      ring
    simp only [hpow, one_mul] at h
    linear_combination h
  set r := n % Q with hr
  have hrQ : r < Q := Nat.mod_lt _ (by omega)
  have hK : 0 ≤ (2 : ℝ) ^ d * M := by positivity
  have hinit : ∀ j < d, ‖ℓ ((T ^ (r + Q * j)) x)‖ ≤ 2 ^ d * M * (1 / 2) ^ j := by
    intro j hj
    have hlt : r + Q * j < Q * (d + 1) := by nlinarith
    have h1 : (1 : ℝ) ≤ 2 ^ d * (1 / 2) ^ j := by
      have e : (2 : ℝ) ^ d = 2 ^ (d - j) * 2 ^ j := by
        rw [← pow_add]
        congr 1
        omega
      rw [e, mul_assoc, ← mul_pow]
      norm_num
      exact one_le_pow₀ (by norm_num)
    calc ‖ℓ ((T ^ (r + Q * j)) x)‖ ≤ M := hM _ hlt
      _ = 1 * M := (one_mul M).symm
      _ ≤ (2 ^ d * (1 / 2) ^ j) * M := mul_le_mul_of_nonneg_right h1 hM0
      _ = 2 ^ d * M * (1 / 2) ^ j := by ring
  have hmain := norm_le_of_linearRecurrence (f := fun j => ℓ ((T ^ (r + Q * j)) x))
    (c := p'.coeff) (N := d) (fun j => hrec r j) hcoeff hK hinit (n / Q)
  have hn : r + Q * (n / Q) = n := Nat.mod_add_div n Q
  simpa only [hn] using hmain

/-- An endomorphism of a space of dimension at most `D` whose eigenvalues are bounded
by `θ < 1` has geometrically decaying scalar orbit sequences `ℓ (T ^ n x)`, with a rate
and a constant depending only on `D`, `θ` and an initial bound on a fixed window. -/
theorem exists_pow_decay_of_eigenvalue_le (D : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ {W : Type v} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (T : Module.End ℂ W), Module.finrank ℂ W ≤ D → (∀ μ, T.HasEigenvalue μ → ‖μ‖ ≤ θ) →
      ∀ (ℓ : W →ₗ[ℂ] ℂ) (x : W) (M : ℝ), (∀ m < Q * (D + 1), ‖ℓ ((T ^ m) x)‖ ≤ M) →
      ∀ n, ‖ℓ ((T ^ n) x)‖ ≤ 2 ^ D * M * (1 / 2) ^ (n / Q) := by
  obtain ⟨Q, hQ1, hQ⟩ := exists_pow_decay_of_roots_le.{v} D hθ0 hθ
  refine ⟨Q, hQ1, ?_⟩
  intro W _ _ _ T hD hev ℓ x M hM n
  set p : ℂ[X] := X ^ (D - Module.finrank ℂ W) * T.charpoly with hp
  have hpm : p.Monic := (monic_X_pow _).mul (LinearMap.charpoly_monic T)
  have hpd : p.natDegree = D := by
    rw [hp, (monic_X_pow _).natDegree_mul (LinearMap.charpoly_monic T), natDegree_X_pow,
      LinearMap.charpoly_natDegree]
    omega
  have hroots : ∀ z ∈ p.roots, ‖z‖ ≤ θ := by
    intro z hz
    rw [hp, roots_mul hpm.ne_zero, roots_X_pow, Multiset.mem_add] at hz
    rcases hz with hz | hz
    · rw [Multiset.mem_nsmul] at hz
      rw [Multiset.mem_singleton.1 hz.2, norm_zero]
      exact hθ0
    · exact hev z ((Module.End.hasEigenvalue_iff_isRoot_charpoly T z).2 (isRoot_of_mem_roots hz))
  have hpx : aeval T p x = 0 := by
    rw [hp, map_mul, LinearMap.aeval_self_charpoly, mul_zero, LinearMap.zero_apply]
  exact hQ T ℓ x p hpm hpd hroots hpx M hM n

/-- Two-parameter version: for two endomorphisms of a space of dimension at most `D`,
both with eigenvalues bounded by `θ < 1`, the scalars `ℓ (T₂ ^ n (T₁ ^ m x))` decay
geometrically in both exponents, from a bound on the finite window of exponents below
`Q * (D + 1)`. The operators need not commute. -/
theorem exists_pow_decay_two_of_eigenvalue_le (D : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ {W : Type v} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (T₁ T₂ : Module.End ℂ W), Module.finrank ℂ W ≤ D →
      (∀ μ, T₁.HasEigenvalue μ → ‖μ‖ ≤ θ) → (∀ μ, T₂.HasEigenvalue μ → ‖μ‖ ≤ θ) →
      ∀ (ℓ : W →ₗ[ℂ] ℂ) (x : W) (M : ℝ),
      (∀ j < Q * (D + 1), ∀ k < Q * (D + 1), ‖ℓ ((T₂ ^ k) ((T₁ ^ j) x))‖ ≤ M) →
      ∀ m n, ‖ℓ ((T₂ ^ n) ((T₁ ^ m) x))‖ ≤
        4 ^ D * M * (1 / 2) ^ (m / Q) * (1 / 2) ^ (n / Q) := by
  obtain ⟨Q, hQ1, hQ⟩ := exists_pow_decay_of_eigenvalue_le.{v} D hθ0 hθ
  refine ⟨Q, hQ1, ?_⟩
  intro W _ _ _ T₁ T₂ hD h1 h2 ℓ x M hM m n
  have step : ∀ k < Q * (D + 1),
      ‖ℓ ((T₂ ^ k) ((T₁ ^ m) x))‖ ≤ 2 ^ D * M * (1 / 2) ^ (m / Q) := by
    intro k hk
    exact hQ T₁ hD h1 (ℓ ∘ₗ (T₂ ^ k)) x M (fun j hj => hM j hj k hk) m
  calc ‖ℓ ((T₂ ^ n) ((T₁ ^ m) x))‖
      ≤ 2 ^ D * (2 ^ D * M * (1 / 2) ^ (m / Q)) * (1 / 2) ^ (n / Q) :=
        hQ T₂ hD h2 ℓ ((T₁ ^ m) x) _ step n
    _ = 4 ^ D * M * (1 / 2) ^ (m / Q) * (1 / 2) ^ (n / Q) := by
      rw [show (4 : ℝ) ^ D = 2 ^ D * 2 ^ D by rw [← mul_pow]; norm_num]
      ring

/-- The two-operator decay after normalizing both operators by a positive
scale `c`: eigenvalues at most `c * θ` give decay of `c ^ (-2n)` times the
diagonal coefficients. -/
theorem exists_pow_decay_two_of_eigenvalue_le_mul (D : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    ∃ Q : ℕ, 1 ≤ Q ∧ ∀ {W : Type v} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (T₁ T₂ : Module.End ℂ W), Module.finrank ℂ W ≤ D → ∀ c : ℝ, 0 < c →
      (∀ μ, T₁.HasEigenvalue μ → ‖μ‖ ≤ c * θ) → (∀ μ, T₂.HasEigenvalue μ → ‖μ‖ ≤ c * θ) →
      ∀ (ℓ : W →ₗ[ℂ] ℂ) (x : W) (M : ℝ),
      (∀ j < Q * (D + 1), ∀ k < Q * (D + 1), ‖ℓ ((T₂ ^ k) ((T₁ ^ j) x))‖ ≤ M * c ^ (j + k)) →
      ∀ n, ‖ℓ ((T₂ ^ n) ((T₁ ^ n) x))‖ ≤
        c ^ (n + n) * (4 ^ D * M * (1 / 2) ^ (n / Q) * (1 / 2) ^ (n / Q)) := by
  obtain ⟨Q, hQ1, hQ⟩ := exists_pow_decay_two_of_eigenvalue_le.{v} D hθ0 hθ
  refine ⟨Q, hQ1, ?_⟩
  intro W _ _ _ T₁ T₂ hD c hc h1 h2 ℓ x M hM n
  have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hval : ∀ j k : ℕ, ℓ (((((c : ℂ)⁻¹) • T₂) ^ k) (((((c : ℂ)⁻¹) • T₁) ^ j) x)) =
      ((c : ℂ)⁻¹) ^ (j + k) * ℓ ((T₂ ^ k) ((T₁ ^ j) x)) := by
    intro j k
    simp only [smul_pow, LinearMap.smul_apply, map_smul, smul_eq_mul, pow_add]
    ring
  have heig : ∀ T : Module.End ℂ W, (∀ μ, T.HasEigenvalue μ → ‖μ‖ ≤ c * θ) →
      ∀ μ, ((((c : ℂ)⁻¹) • T)).HasEigenvalue μ → ‖μ‖ ≤ θ := by
    intro T hT μ hμ
    obtain ⟨y, hy⟩ := hμ.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hy
    have hTy : T y = ((c : ℂ) * μ) • y := by
      have h := congrArg (fun u => (c : ℂ) • u) hy.1
      simp only [LinearMap.smul_apply, smul_smul, mul_inv_cancel₀ hc0, one_smul] at h
      exact h
    have hE : T.HasEigenvalue ((c : ℂ) * μ) :=
      Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hTy, hy.2⟩)
    have hb := hT _ hE
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le] at hb
    exact le_of_mul_le_mul_left hb hc
  have hwin : ∀ j < Q * (D + 1), ∀ k < Q * (D + 1),
      ‖ℓ (((((c : ℂ)⁻¹) • T₂) ^ k) (((((c : ℂ)⁻¹) • T₁) ^ j) x))‖ ≤ M := by
    intro j hj k hk
    rw [hval, norm_mul, norm_pow, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le]
    calc c⁻¹ ^ (j + k) * ‖ℓ ((T₂ ^ k) ((T₁ ^ j) x))‖
        ≤ c⁻¹ ^ (j + k) * (M * c ^ (j + k)) :=
          mul_le_mul_of_nonneg_left (hM j hj k hk) (by positivity)
      _ = M := by
          rw [inv_pow, mul_comm M, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  have hmain := hQ _ _ hD (heig T₁ h1) (heig T₂ h2) ℓ x M hwin n n
  have hT : ℓ ((T₂ ^ n) ((T₁ ^ n) x)) =
      (c : ℂ) ^ (n + n) * ℓ (((((c : ℂ)⁻¹) • T₂) ^ n) (((((c : ℂ)⁻¹) • T₁) ^ n) x)) := by
    rw [hval, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc0, one_pow, one_mul]
  rw [hT, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hc.le]
  exact mul_le_mul_of_nonneg_left hmain (by positivity)

end Langlands.HarishChandraSchwartz
