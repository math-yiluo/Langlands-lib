import Langlands.Shimura.PEL.HarrisTaylorCMPeriodAverage

/-! # Signs of twists of the averaged period form -/

noncomputable section
open Langlands.AbelianScheme Langlands.Shimura.RegularHodge NumberField
open scoped TensorProduct ComplexConjugate

set_option maxHeartbeats 700000
set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.InitialPolarization

variable {M : Type} [Field M] [NumberField M] [IsCMField M]
  (ψ : LinearMap.BilinForm ℚ M) (H : CMTraceBasis M)

local notation "V" => (ℝ ⊗[ℚ] M)
local notation "σ" => IsCMField.complexConj M
local notation "B" => averageForm ψ H

/-- The averaged form with a multiplier on the second argument. -/
def averageTwist (c : M) : LinearMap.BilinForm ℚ M :=
  (B).compl₂ (LinearMap.mul ℚ M c)

theorem averageForm_apply (x y : M) :
    B x y = ∑ i, H.weight i • ψ (H.basis i * x) (H.basis i * y) := by
  simp [averageForm, LinearMap.sum_apply]

theorem averageForm_adjoint (a x y : M) : B (a * x) y = B x (σ a * y) := by
  rw [averageForm_apply, averageForm_apply]
  have he := H.average (ψ.compl₁₂ (LinearMap.mul ℚ M x) (LinearMap.mul ℚ M y)) a
  simpa only [LinearMap.compl₁₂_apply, LinearMap.mul_apply', mul_left_comm, mul_assoc,
    mul_comm] using he

theorem averageForm_row (c x y : M) :
    averageTwist ψ H c x y = B 1 (c * (σ x * y)) := by
  change B x (c * y) = _
  simpa only [mul_one, mul_left_comm] using averageForm_adjoint ψ H x 1 (c * y)

theorem averageForm_alt (hψ : ψ.IsAlt) : (B).IsAlt := by
  intro x
  rw [averageForm_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [hψ.self_eq_zero, smul_zero]

theorem averageTwist_fixed (c : M) (hψ : ψ.IsAlt) (ha : (averageTwist ψ H c).IsAlt)
    (hne : ∃ x, B 1 (c * x) ≠ 0) : σ c = c := by
  have hz (y : M) : B 1 ((σ c - c) * y) = 0 := by
    rw [sub_mul, map_sub, ← averageForm_adjoint, mul_one, sub_eq_zero]
    rw [← (averageForm_alt ψ H hψ).neg_eq y c]
    have he := ha.neg_eq y 1
    change -B y (c * 1) = B 1 (c * y) at he
    rwa [mul_one] at he
  by_contra h
  obtain ⟨x, hx⟩ := hne
  exact hx (by simpa only [mul_div_cancel₀ _ (sub_ne_zero.mpr h)] using hz (c * x / (σ c - c)))

theorem averageTwist_real (c : M) (x y : V) :
    (averageTwist ψ H c).baseChange ℝ x y =
      (B).baseChange ℝ x ((1 ⊗ₜ[ℚ] c) * y) := by
  induction x using TensorProduct.inductionOn with
  | add x z ih iz => simp only [map_add, LinearMap.add_apply, ih, iz]
  | tmul r a =>
    induction y using TensorProduct.inductionOn with
    | add y z ih iz => simp only [map_add, mul_add, ih, iz]
    | tmul s b => rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl

theorem averageForm_real (x y : V) :
    (B).baseChange ℝ x y = ∑ i, (H.weight i : ℝ) * ψ.baseChange ℝ
      ((1 ⊗ₜ[ℚ] H.basis i) * x) ((1 ⊗ₜ[ℚ] H.basis i) * y) := by
  induction x using TensorProduct.inductionOn with
  | add x z ih iz => simp only [map_add, LinearMap.add_apply, mul_add, Finset.sum_add_distrib, ih, iz]
  | tmul r a =>
    induction y using TensorProduct.inductionOn with
    | add y z ih iz => simp only [map_add, mul_add, Finset.sum_add_distrib, ih, iz]
    | tmul s b =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.BilinForm.baseChange_tmul,
        averageForm_apply, Finset.sum_smul, Rat.smul_def, Rat.cast_id, Rat.cast_mul,
        mul_assoc]

theorem averageForm_positive (J : V) (hp : ∀ x : V, x ≠ 0 → 0 < ψ.baseChange ℝ x (x * J))
    (x : V) (hx : x ≠ 0) : 0 < (B).baseChange ℝ x (x * J) := by
  rw [averageForm_real]
  let : NeZero (Module.finrank ℚ M) := ⟨Module.finrank_pos.ne'⟩
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  rw [← mul_assoc (1 ⊗ₜ[ℚ] H.basis i) x J]
  apply mul_pos (by exact_mod_cast H.weight_pos i)
  apply hp
  have hu : IsUnit ((1 : ℝ) ⊗ₜ[ℚ] H.basis i) :=
    (isUnit_iff_ne_zero.mpr (H.basis.ne_zero i)).map
      (Algebra.TensorProduct.includeRight : M →ₐ[ℚ] V)
  exact fun h => hx (hu.mul_right_eq_zero.mp h)

private theorem annihilator {R : Type} [CommRing R] [Algebra ℝ R] [FiniteDimensional ℝ R]
    (φ : R →ₐ[ℝ] ℂ) (z : R) (hz : φ z = 0) : ∃ x : R, x ≠ 0 ∧ z * x = 0 := by
  by_contra! h
  have hinj : Function.Injective (LinearMap.mul ℝ R z) := by
    intro x y he
    by_contra hne
    exact h (x - y) (sub_ne_zero.mpr hne) (by rw [mul_sub, sub_eq_zero]; exact he)
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.mp hinj) 1
  change z * x = 1 at hx
  exact zero_ne_one (α := ℂ) (by simpa [hz] using congrArg φ hx)

/-- Compare the orientations of two complex structures when the second
polarizes a twist of the first alternating form. -/
theorem averageTwist_sign (c : M) (hc : σ c = c) (J J' : V)
    (hJ : J ^ 2 = -1) (hJ' : J' ^ 2 = -1)
    (hp : ∀ x : V, x ≠ 0 → 0 < ψ.baseChange ℝ x (x * J))
    (hp' : ∀ x : V, x ≠ 0 → 0 < (averageTwist ψ H c).baseChange ℝ x (x * J'))
    (φ : V →ₐ[ℝ] ℂ) :
    ∃ r : ℝ, 0 < r ∧ φ (1 ⊗ₜ[ℚ] c) * φ J' = (r : ℂ) * φ J := by
  let τ : M →+* ℂ := φ.toRingHom.comp
    (Algebra.TensorProduct.includeRight : M →ₐ[ℚ] V).toRingHom
  have he : τ c = conj (τ c) := by
    simpa only [hc] using IsCMField.complexEmbedding_complexConj M τ c
  have hr : φ (1 ⊗ₜ[ℚ] c) = ((τ c).re : ℂ) := by
    change τ c = _
    apply Complex.ext
    · rfl
    · have h := congrArg Complex.im he
      rw [Complex.conj_im] at h
      rw [Complex.ofReal_im]
      linarith
  have hs : φ J' ^ 2 = φ J ^ 2 := by rw [← map_pow, ← map_pow, hJ, hJ']
  have hsc : ∃ r : ℝ, φ (1 ⊗ₜ[ℚ] c) * φ J' = (r : ℂ) * φ J := by
    rw [hr]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · exact ⟨(τ c).re, by rw [h]⟩
    · exact ⟨-(τ c).re, by rw [h, Complex.ofReal_neg, neg_mul, mul_neg]⟩
  obtain ⟨r, hr⟩ := hsc
  refine ⟨r, ?_, hr⟩
  obtain ⟨x, hx, hz⟩ := annihilator φ ((1 ⊗ₜ[ℚ] c) * J' - r • J) (by
    rw [map_sub, map_mul, map_smul, Complex.real_smul, sub_eq_zero, hr])
  rw [sub_mul, smul_mul_assoc, sub_eq_zero, mul_comm J x, mul_assoc, mul_comm J' x] at hz
  have h := hp' x hx
  rw [averageTwist_real, hz, map_smul, smul_eq_mul] at h
  exact pos_of_mul_pos_left h (averageForm_positive ψ H J hp x hx).le

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.InitialPolarization
