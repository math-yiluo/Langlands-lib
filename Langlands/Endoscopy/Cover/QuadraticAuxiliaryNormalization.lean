import Langlands.Endoscopy.Cover.QuadraticAuxiliaryConjugacy
import Langlands.Endoscopy.EllipticSL2.TorusExtension

/-! # Whittaker normalization and recovery of elliptic auxiliary data -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 Langlands.GroupTheory Data.SL2EllipticTorus
open scoped Classical MatrixGroups
attribute [local instance] quadraticSmul quadraticAction extensionTopology extension_moduleTopology
  extension_ring extension_t2 relative_topologicalGroup torus_isTopologicalGroup
attribute [local instance high] torusTopology

variable {F : Type} [NontriviallyNormedField F] [CharZero F] {d : F} [Fact (¬ IsSquare d)]

private theorem regular_square_lift (d : F) [Fact (¬ IsSquare d)] :
    ∃ x : (Extension d)ˣ, (hilbertMap d x).val.val.im ≠ 0 ∧
      (hilbertMap d (x * x)).val.val.im ≠ 0 := by
  have hs : ∃ a : F, a ≠ 0 ∧ 1 + d * a ^ 2 ≠ 0 := by
    by_cases h : d = -1
    · exact ⟨2, two_ne_zero, by rw [h]; norm_num⟩
    · exact ⟨1, one_ne_zero, by simpa [add_comm, ne_eq, eq_neg_iff_add_eq_zero] using h⟩
  obtain ⟨a,ha,ha'⟩ := hs
  obtain ⟨x,hx⟩ := hilbertMap_surjective (cayley d a)
  have hi : (cayley d a).val.val.im ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero ha)
    (cayley_den_ne_zero d a)
  have hr : (cayley d a).val.val.re ≠ 0 := div_ne_zero ha' (cayley_den_ne_zero d a)
  refine ⟨x, ?_⟩
  rw [map_mul, hx]
  refine ⟨hi, ?_⟩
  change ((cayley d a).val.val * (cayley d a).val.val).im ≠ 0
  rw [QuadraticAlgebra.im_mul, mul_comm, ← two_mul, zero_mul, zero_mul, add_zero]
  exact mul_ne_zero two_ne_zero (mul_ne_zero hi hr)

/-- The regular lifts determine a nonzero scalar times a character, including
both the scalar and its values at the singular lifts. -/
theorem auxiliaryScalar_ext {A B : ℂ} (hA : A ≠ 0) (ρ σ : (Extension d)ˣ →ₜ* ℂˣ)
    (h : ∀ y, (hilbertMap d y).val.val.im ≠ 0 → A * (ρ y : ℂ) = B * (σ y : ℂ)) :
    A = B ∧ ρ = σ := by
  obtain ⟨x,hx,hxx⟩ := regular_square_lift d
  have he := h x hx
  have hn := mul_ne_zero hA (ρ x).ne_zero
  have hs := h (x * x) hxx
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, ← he] at hs
  have he' := mul_left_cancel₀ hn hs
  rw [← he'] at he
  have hab := mul_right_cancel₀ (ρ x).ne_zero he
  refine ⟨hab, ContinuousMonoidHom.ext fun y => Units.ext ?_⟩
  rw [← hab] at h
  by_cases hy : (hilbertMap d y).val.val.im ≠ 0
  · exact mul_left_cancel₀ hA (h y hy)
  push Not at hy
  have hr : (hilbertMap d y).val.val.re ≠ 0 :=
    fun e => (hilbertMap d y).val.ne_zero (QuadraticAlgebra.ext e hy)
  have hyx : (hilbertMap d (y * x)).val.val.im ≠ 0 := by
    rw [map_mul]
    change ((hilbertMap d y).val.val * (hilbertMap d x).val.val).im ≠ 0
    rw [QuadraticAlgebra.im_mul, hy]
    simpa using mul_ne_zero hr hx
  have he'' := mul_left_cancel₀ hA (h _ hyx)
  rw [map_mul, map_mul, Units.val_mul, Units.val_mul, ← he'] at he''
  exact mul_right_cancel₀ (ρ x).ne_zero he''

variable {u : Fˣ} {χ : (Extension d)ˣ →ₜ* ℂˣ} {r : Relative d u → ℂˣ × ℂˣ}
  (hχ : IsChi d χ.toMonoidHom) (hr : IsAuxiliaryCocycle (parity d u).ker (parity_index d u) r)
  (s : Fˣ) (hl : LocalClasses d) (hu : u ∉ normSubgroup d) (v : AbsoluteValue F ℝ) (t : Fˣ)
  (L : ℂ)

/-- Whittaker-normalized relative Weil factor on the induced auxiliary torus. -/
def auxiliaryWhittaker (y : (Extension d)ˣ) (δ : SL(2, F)) : ℂ :=
  L⁻¹ * auxiliaryDeltaZero hχ hr s v t y δ

include hl hu in
theorem auxiliaryDeltaZero_pin (k : Fˣ) (y : (Extension d)ˣ) (δ : SL(2, F)) :
    auxiliaryDeltaZero hχ hr s v (k * t) y δ =
      normWeight d (k : F) * auxiliaryDeltaZero hχ hr s v t y δ := by
  let p : auxiliaryPullback d := ⟨(y,rootSection d (hilbertMap d y)),
    (rootProjection_section _).symm⟩
  change auxiliaryDeltaZero _ _ _ _ _ p.val.1 _ = _ * auxiliaryDeltaZero _ _ _ _ _ p.val.1 _
  rw [auxiliaryDeltaZero_root hχ hr s hl hu, auxiliaryDeltaZero_root hχ hr s hl hu,
    pinnedRoot_change hl]
  simp only [mul_assoc]

include hl hu in
theorem auxiliaryWhittaker_scale (a k : Fˣ) (y : (Extension d)ˣ) (δ : SL(2, F)) :
    auxiliaryWhittaker hχ hr s v (k * t) (normWeight d (a : F) * L) y δ =
      normWeight d ((k / a : Fˣ) : F) * auxiliaryWhittaker hχ hr s v t L y δ := by
  have hi : (normWeight d (a : F))⁻¹ = normWeight d (a : F) :=
    inv_eq_of_mul_eq_one_right (by rw [← sq, normWeight_sq a.ne_zero])
  rw [auxiliaryWhittaker, auxiliaryWhittaker, auxiliaryDeltaZero_pin hχ hr s hl hu,
    mul_inv_rev, hi, Units.val_div_eq_div_val, normWeight_div hl]
  ring

variable {L} (hL : L ^ 2 = normWeight d (-1))

include hl hu hL in
theorem auxiliaryWhittaker_eq (y : (Extension d)ˣ) (δ : SL(2, F)) :
    auxiliaryWhittaker hχ hr s v t L y δ = normWeight d (t : F) * L *
      (auxiliaryTwist hr y : ℂ) * factor v 1 (hilbertMap d y) δ := by
  have h := whittakerClassical_mul_rootFactor χ.toMonoidHom _ v L hl hχ
    ((hχ.comparison_iff _).mpr rfl) hL s t (hilbertMap d y) δ
  unfold whittakerClassical at h
  have hf : factor v L (hilbertMap d y) δ = L * factor v 1 (hilbertMap d y) δ := by
    unfold factor baseFactor
    split <;> ring
  rw [auxiliaryWhittaker, auxiliaryDeltaZero_pinned hχ hr s hl hu, pinnedAuxiliary,
    auxiliaryLift_apply, mul_right_comm _ _ (rootFactor v δ), ← mul_assoc, ← mul_assoc, h, hf]
  change _ * _ * (auxiliaryTwist hr y : ℂ) = _
  ring

omit [CharZero F] in
theorem auxiliaryNormalization_ne_zero (hL : L ^ 2 = normWeight d (-1)) (t : Fˣ) :
    normWeight d (t : F) * L ≠ 0 := by
  refine mul_ne_zero (fun h => ?_) (fun h => ?_)
  · simpa [h] using normWeight_sq (d := d) t.ne_zero
  · have hn := normWeight_sq (d := d) (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))
    rw [← hL, h] at hn
    norm_num at hn

variable {χ' : (Extension d)ˣ →ₜ* ℂˣ} {u' : Fˣ} {r' : Relative d u' → ℂˣ × ℂˣ}
  (hu' : u' ∉ normSubgroup d) (hχ' : IsChi d χ'.toMonoidHom)
  (hr' : IsAuxiliaryCocycle (parity d u').ker (parity_index d u') r')
  (s' t' : Fˣ) {L' : ℂ} (hL' : L' ^ 2 = normWeight d (-1))

include hl hu hu' hL hL' in
theorem auxiliaryWhittaker_eq_iff :
    auxiliaryWhittaker hχ hr s v t L = auxiliaryWhittaker hχ' hr' s' v t' L' ↔
      normWeight d (t : F) * L = normWeight d (t' : F) * L' ∧
        auxiliaryCharacter hr = auxiliaryCharacter hr' := by
  constructor
  · intro h
    have he := auxiliaryScalar_ext (auxiliaryNormalization_ne_zero hL t)
      (B := normWeight d (t' : F) * L') (auxiliaryTwist hr) (auxiliaryTwist hr')
    have hh : ∀ y, (hilbertMap d y).val.val.im ≠ 0 →
        normWeight d (t : F) * L * (auxiliaryTwist hr y : ℂ) =
        normWeight d (t' : F) * L' * (auxiliaryTwist hr' y : ℂ) := by
      intro y hy
      let δ := embed d (hilbertMap d y)
      have hn := (factor_ne_zero_iff v 1 hl one_ne_zero (hilbertMap d y) δ).mpr ⟨hy,rfl⟩
      apply mul_right_cancel₀ hn
      rw [← auxiliaryWhittaker_eq hχ hr s hl hu v t hL,
        ← auxiliaryWhittaker_eq hχ' hr' s' hl hu' v t' hL', h]
    exact ⟨(he hh).1, inv_injective (he hh).2⟩
  · rintro ⟨he,hη⟩
    funext y δ
    rw [auxiliaryWhittaker_eq hχ hr s hl hu v t hL,
      auxiliaryWhittaker_eq hχ' hr' s' hl hu' v t' hL', he, auxiliaryTwist, hη]
    rfl

omit [CharZero F] in
theorem auxiliaryNormalization_scale_iff (hl : LocalClasses d) (t : Fˣ)
    (hL : L ^ 2 = normWeight d (-1)) (a k : Fˣ) :
    normWeight d ((k * t : Fˣ) : F) * (normWeight d (a : F) * L) =
      normWeight d (t : F) * L ↔ k / a ∈ normSubgroup d := by
  have he : normWeight d ((k * t : Fˣ) : F) * (normWeight d (a : F) * L) =
      normWeight d ((k / a : Fˣ) : F) * (normWeight d (t : F) * L) := by
    rw [Units.val_mul, normWeight_mul hl, Units.val_div_eq_div_val, normWeight_div hl]
    ring
  rw [he, mul_eq_right₀ (auxiliaryNormalization_ne_zero hL t), normWeight_unit,
    Langlands.LocalClassField.normSign]
  change (if k / a ∈ normSubgroup d then (1 : ℂ) else -1) = 1 ↔ _
  by_cases hk : k / a ∈ normSubgroup d <;> norm_num [hk]

include hl hu hL in
theorem auxiliaryWhittaker_scale_iff [ProperSpace F]
    {r₂ : Relative d u → ℂˣ × ℂˣ}
    (hr₂ : IsAuxiliaryCocycle (parity d u).ker (parity_index d u) r₂) (a k : Fˣ) :
    auxiliaryWhittaker hχ' hr₂ s' v (k * t) (normWeight d (a : F) * L) =
      auxiliaryWhittaker hχ hr s v t L ↔ k / a ∈ normSubgroup d ∧
        ∃ p : ℂˣ × ℂˣ, ∀ g : endoscopicGroup (parity d u).ker (parity_index d u),
          auxiliaryEmbedding _ _ hr₂ (parity_open d u) g = SemidirectProduct.inl p *
            auxiliaryEmbedding _ _ hr (parity_open d u) g * (SemidirectProduct.inl p)⁻¹ := by
  have ha : (normWeight d (a : F) * L) ^ 2 = normWeight d (-1) := by
    rw [mul_pow, normWeight_sq a.ne_zero, one_mul, hL]
  rw [auxiliaryWhittaker_eq_iff hχ' hr₂ s' hl hu v (k * t) ha hu hχ hr s t hL,
    auxiliaryNormalization_scale_iff hl t hL, ← weilMu_eq_iff hl hr₂ hr,
    weilMu_eq_iff_conjugate hr hr₂ hl]

end Langlands.Endoscopy.Cover.EndoscopicSL2
