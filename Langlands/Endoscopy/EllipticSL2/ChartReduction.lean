import Langlands.Endoscopy.EllipticSL2.Dilation
import Langlands.Endoscopy.EllipticSL2.SchwartzTransfer

/-! # Reduction of elliptic transfer to the chart with nonzero upper-right entry -/

noncomputable section

open scoped MatrixGroups Topology
open MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [NontriviallyNormedField F] {v : AbsoluteValue F ℝ}

private def pullTest (e : SL(2, F) ≃ₜ SL(2, F)) (f : SchwartzBruhat (SL(2, F))) :
    SchwartzBruhat (SL(2, F)) :=
  ⟨f ∘ e, f.locallyConstant.comp_continuous e.continuous, f.hasCompactSupport.comp_homeomorph e⟩

/-- The part of a test anti-invariant under diagonal conjugation modulo inner conjugation. -/
def alternatingTest (u : Fˣ) (f : SchwartzBruhat (SL(2, F))) : SchwartzBruhat (SL(2, F)) :=
  (2 : ℂ)⁻¹ • (f - pullTest (dilateEquiv u).toHomeomorph f)

theorem alternatingTest_diagonal (u : Fˣ) (f : SchwartzBruhat (SL(2, F)))
    (δ : SL(2, F)) (hy : δ.val 0 1 = 0) (hz : δ.val 1 0 = 0) : alternatingTest u f δ = 0 := by
  have he : dilate u δ = δ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dilate_val, hy, hz]
  change (2 : ℂ)⁻¹ * (f δ - f (dilate u δ)) = 0
  rw [he, sub_self, mul_zero]

private theorem cut_test (hv : Continuous v) (hna : IsNonarchimedean v)
    (f : SchwartzBruhat (SL(2, F))) (hd : ∀ δ : SL(2, F), δ.val 0 1 = 0 → δ.val 1 0 = 0 → f δ = 0) :
    ∃ g : SchwartzBruhat (SL(2, F)), (∀ δ : SL(2, F), δ.val 0 1 = 0 → g δ = 0) ∧
      ∀ δ : SL(2, F), δ.val 1 0 = 0 → g δ = f δ := by
  let y := fun δ : SL(2, F) => δ.val 0 1
  let z := fun δ : SL(2, F) => δ.val 1 0
  have hy : Continuous y := by unfold y; fun_prop
  have hz : Continuous z := by unfold z; fun_prop
  let g := fun δ : SL(2, F) => if v (z δ) < v (y δ) then f δ else 0
  have hg : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun δ => ?_
    have hδ := (IsLocallyConstant.iff_eventually_eq _).mp f.locallyConstant δ
    rcases lt_trichotomy (v (z δ)) (v (y δ)) with h | h | h
    · filter_upwards [hδ, (hv.comp hz).continuousAt.eventually_lt (hv.comp hy).continuousAt h]
        with x hx hx'
      exact (ite_eq_left hx').trans (hx.trans (ite_eq_left h).symm)
    · by_cases he : y δ = 0
      · have he' : z δ = 0 := (v.eq_zero).mp (by rw [h, he, map_zero])
        filter_upwards [hδ] with x hx
        simp [g, hx, hd δ he he']
      · have he' : z δ ≠ 0 := fun hz' => he ((v.eq_zero).mp (by rw [← h, hz', map_zero]))
        filter_upwards [hδ, hy.continuousAt.eventually (absoluteValue_eventually_eq hv hna he),
          hz.continuousAt.eventually (absoluteValue_eventually_eq hv hna he')] with x hx h₁ h₂
        simp only [g, hx, h₁, h₂]
    · filter_upwards [(hv.comp hy).continuousAt.eventually_lt (hv.comp hz).continuousAt h] with x hx
      exact (ite_eq_right (not_lt_of_ge hx.le)).trans (ite_eq_right (not_lt_of_ge h.le)).symm
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.intro f.hasCompactSupport
    intro δ hδ
    simp [g, image_eq_zero_of_notMem_tsupport hδ]
  refine ⟨⟨g, hg, hc⟩, fun δ h => ?_, fun δ h => ?_⟩
  · change g δ = 0
    simp [g, y, h, not_lt_of_ge (v.nonneg (z δ))]
  · change g δ = f δ
    by_cases hy' : y δ = 0
    · simp [g, hd δ hy' h]
    · simp [g, z, h, v.pos hy']

private def weyl (F : Type) [NontriviallyNormedField F] : SL(2, F) :=
  ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩

private def switchChart (F : Type) [NontriviallyNormedField F] : SL(2, F) ≃ₜ SL(2, F) :=
  (Homeomorph.mulLeft (weyl F)⁻¹).trans (Homeomorph.mulRight (weyl F))

private theorem switchChart_entry (δ : SL(2, F)) :
    (switchChart F δ).val 1 0 = -δ.val 0 1 := by
  change ((weyl F)⁻¹ * δ * weyl F).val 1 0 = _
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_inv]
  simp [weyl, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

variable [ProperSpace F] [CharZero F] [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))]
  (μ : Measure (SL(2, F))) [μ.IsHaarMeasure] {d : F} [Fact (¬ IsSquare d)]
  [MeasurableSpace (Torus d)] (dt : Measure (Torus d)) (L : ℂ) (t : Fˣ) {u : Fˣ}

private theorem switchChart_orbit (f : SchwartzBruhat (SL(2, F))) (δ : SL(2, F)) :
    groupOrbit μ (pullTest (switchChart F) f) δ = groupOrbit μ f δ := by
  have := sl2_rightInvariant μ
  change (∫ x, f ((weyl F)⁻¹ * (x⁻¹ * δ * x) * weyl F) ∂μ) = _
  simpa only [groupOrbit, mul_inv_rev, mul_assoc] using
    integral_mul_right_eq_self (μ := μ) (fun x => f (x⁻¹ * δ * x)) (weyl F)

theorem regularTransfer_alternatingTest (hl : LocalClasses d) (hu : u ∉ normSubgroup d)
    (v : AbsoluteValue F ℝ) (f : SchwartzBruhat (SL(2, F))) :
    regularTransferLinear μ dt L t v u (alternatingTest u f) = regularTransferLinear μ dt L t v u f := by
  have hs : regularTransferLinear μ dt L t v u (pullTest (dilateEquiv u).toHomeomorph f) =
      -regularTransferLinear μ dt L t v u f := by
    funext w
    change regularTransfer μ dt (f ∘ dilate u) v L t u w = -regularTransfer μ dt f v L t u w
    by_cases hw : w.val.val.im ≠ 0
    · rw [regularTransfer_expand μ dt L t hl hu hw, regularTransfer_expand μ dt L t hl hu hw]
      have hx : orbitRep w u true = dilate u (embed d w) := rfl
      rw [hx, groupOrbit_dilate_sq, orbitRep, groupOrbit_dilate]
      ring
    · simp [regularTransfer, hw]
  rw [alternatingTest, map_smul, map_sub, hs, sub_neg_eq_add, ← two_smul ℂ, inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

theorem exists_upper_test (hv : Continuous v) (hna : IsNonarchimedean v)
    (hl : LocalClasses d) (hu : u ∉ normSubgroup d) (f : SchwartzBruhat (SL(2, F))) :
    ∃ g : SchwartzBruhat (SL(2, F)), (∀ δ : SL(2, F), δ.val 0 1 = 0 → g δ = 0) ∧
      regularTransferLinear μ dt L t v u g = regularTransferLinear μ dt L t v u f := by
  let h := alternatingTest u f
  obtain ⟨g, hg, hg'⟩ := cut_test hv hna h (alternatingTest_diagonal u f)
  refine ⟨g + pullTest (switchChart F) (h - g), fun δ hy => ?_, ?_⟩
  · change g δ + (h (switchChart F δ) - g (switchChart F δ)) = 0
    rw [hg δ hy, hg' _ (by rw [switchChart_entry, hy, neg_zero]), sub_self, add_zero]
  · have he : regularTransferLinear μ dt L t v u (pullTest (switchChart F) (h - g)) =
        regularTransferLinear μ dt L t v u (h - g) := by
      funext w
      change regularTransfer μ dt (pullTest (switchChart F) (h - g)) v L t u w =
        regularTransfer μ dt (h - g : SchwartzBruhat (SL(2, F))) v L t u w
      simp only [regularTransfer, switchChart_orbit]
    rw [map_add, he, ← map_add, add_sub_cancel, regularTransfer_alternatingTest μ dt L t hl hu]

end Langlands.Endoscopy.EllipticSL2
