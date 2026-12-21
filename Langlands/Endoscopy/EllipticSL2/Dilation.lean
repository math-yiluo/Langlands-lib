import Langlands.Endoscopy.EllipticSL2.GroupIntegral

/-! # The diagonal action on SL₂ preserves Haar measure -/

noncomputable section

open scoped MatrixGroups NNReal
open MeasureTheory MeasureTheory.Measure

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [NormedField F]

/-- Conjugation by the diagonal matrix with entries `u, 1`. -/
def dilateEquiv (u : Fˣ) : SL(2, F) ≃ₜ* SL(2, F) where
  toFun := dilate u
  invFun := dilate u⁻¹
  left_inv := dilate_cancel u
  right_inv x := by simpa only [inv_inv] using dilate_cancel u⁻¹ x
  map_mul' := (dilate u).map_mul
  continuous_toFun := dilate_continuous u
  continuous_invFun := dilate_continuous u⁻¹

theorem dilate_mul (u v : Fˣ) (x : SL(2, F)) : dilate (u * v) x = dilate u (dilate v x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dilate_val, mul_assoc, mul_comm]

theorem dilate_sq_inner (u : Fˣ) : ∃ a : SL(2, F), ∀ x : SL(2, F),
    dilate u (dilate u x) = a * x * a⁻¹ := by
  let a : SL(2, F) := ⟨!![(u : F), 0; 0, (↑u⁻¹ : F)], by simp [Matrix.det_fin_two]⟩
  refine ⟨a, fun x => ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, dilate_val, dilate_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, a] <;> field_simp

attribute [local instance] sl2_locallyCompact sl2_secondCountable

variable [ProperSpace F] [CharZero F] [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))]
  (μ : Measure (SL(2, F))) [μ.IsHaarMeasure]

theorem dilate_preserving (u : Fˣ) : MeasurePreserving (dilate u) μ μ := by
  have hm := (dilate_continuous u).measurable
  have hi : IsHaarMeasure (μ.map (dilate u)) := (dilateEquiv u).isHaarMeasure_map μ
  have hr := sl2_rightInvariant μ
  have h2 : (μ.map (dilate u)).map (dilate u) = μ := by
    obtain ⟨a, ha⟩ := dilate_sq_inner u
    have he : dilate u ∘ dilate u = (· * a⁻¹) ∘ (a * ·) := funext ha
    rw [Measure.map_map hm hm, he, ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      map_mul_left_eq_self, map_mul_right_eq_self]
  let r := haarScalarFactor (μ.map (dilate u)) μ
  have hs : μ.map (dilate u) = r • μ := isMulLeftInvariant_eq_smul _ _
  have he : (r * r) • μ = μ := by
    rw [hs, Measure.map_smul r hm.aemeasurable, hs, smul_smul] at h2
    exact h2
  have hr1 : r * r = 1 := by
    have h (ν : Measure (SL(2, F))) [IsFiniteMeasureOnCompacts ν] [IsMulLeftInvariant ν]
        (hν : ν = μ) : haarScalarFactor ν μ = 1 := by
      subst ν
      exact haarScalarFactor_self μ
    simpa only [haarScalarFactor_smul, haarScalarFactor_self, smul_eq_mul, mul_one] using h _ he
  have hr' : r = 1 := (sq_eq_sq₀ (show 0 ≤ r from zero_le) zero_le_one).mp
    (by rw [sq, hr1, one_pow])
  exact ⟨hm, by rw [hs, hr', one_smul]⟩

theorem groupOrbit_dilate (u : Fˣ) (f : SL(2, F) → ℂ) (δ : SL(2, F)) :
    groupOrbit μ (f ∘ dilate u) δ = groupOrbit μ f (dilate u δ) := by
  have he : MeasurableEmbedding (dilate u) := (dilateEquiv u).toHomeomorph.measurableEmbedding
  simpa only [groupOrbit, Function.comp_apply, map_mul, map_inv] using
    (dilate_preserving μ u).integral_comp he (fun x => f (x⁻¹ * dilate u δ * x))

theorem groupOrbit_dilate_sq (u : Fˣ) (f : SL(2, F) → ℂ) (δ : SL(2, F)) :
    groupOrbit μ (f ∘ dilate u) (dilate u δ) = groupOrbit μ f δ := by
  obtain ⟨a, ha⟩ := dilate_sq_inner u
  rw [groupOrbit_dilate, ha]
  apply groupOrbit_isConj
  exact (isConj_iff.mpr ⟨a, rfl⟩).symm

end Langlands.Endoscopy.EllipticSL2
