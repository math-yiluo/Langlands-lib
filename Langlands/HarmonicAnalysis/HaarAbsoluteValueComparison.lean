import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.LocalField.ResidueNormalization
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! # Normalization of the Haar absolute value -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open LocalField MeasureTheory.Measure
open LinearHaarScaling.Internal (absE)

universe u

/-- The additive Haar scaling factor equals the residue-normalized absolute
value and is a fixed positive power of the compatible local norm. -/
def HaarAbsoluteValueComparisonStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F],
    letI := LocalGalois.localNormedField F
    (∀ x : F, (absE x).toReal = residueNormalizedAbsoluteValue F x) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ x : F, (absE x).toReal = ‖x‖ ^ r

theorem haarAbsoluteValueComparison : HaarAbsoluteValueComparisonStatement.{u} := by
  intro F _ _ _ _
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let ϖ := uniformizer F
  have hϖ0 : ϖ ≠ 0 := uniformizer_ne_zero F
  let p := Units.mk0 ϖ hϖ0
  let v := ValuativeRel.valuation F
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have heϖ : e (v ϖ) = WithZero.exp (-1) := by
    have h := ord_uniformizer F
    rw [FML.ord_of_ne_zero F hϖ0, ← WithTop.coe_one, WithTop.coe_inj] at h
    change -WithZero.log (e (v ϖ)) = 1 at h
    have hv : e (v ϖ) ≠ 0 := by simpa [e, v] using hϖ0
    rw [← WithZero.exp_log hv, show WithZero.log (e (v ϖ)) = -1 by omega]
  have hπ : GeneralLinear.Iwasawa.IsUniformizingElement v p := by
    refine ⟨?_, fun x hx => ?_⟩
    · change v ϖ < 1
      rw [← e.strictMono.lt_iff_lt, heϖ, map_one, WithZero.exp_lt_one_iff]
      norm_num
    · have hv : e (v x) ≠ 0 := by simpa [e, v] using hx
      refine ⟨-WithZero.log (e (v x)), e.injective ?_⟩
      change e (v x) = e (v ϖ ^ (-WithZero.log (e (v x))))
      rw [map_zpow₀, heϖ, ← WithZero.exp_zsmul, smul_neg, smul_eq_mul, mul_one,
        neg_neg, WithZero.exp_log hv]
  have habv : ∀ x : F, (absE x).toReal = residueNormalizedAbsoluteValue F x := by
    intro x
    by_cases hx : x = 0
    · rw [hx, map_zero]
      unfold absE
      rw [map_zero]
      simp
    let a := Units.mk0 x hx
    have hunit (y : F) (hy : v y = 1) : residueNormalizedAbsoluteValue F y = 1 := by
      have hy0 : y ≠ 0 := by rintro rfl; simp [v] at hy
      let b := Units.mk0 y hy0
      have hb : b ∈ FML.unitGroup F := by
        rw [Valuation.mem_unitGroup_iff]
        exact hy
      exact residueNormalizedAbsoluteValue_unit F b hb
    have h := distribHaarChar_eq_absUnits (F := F) (residueCardinality F) rfl
      (residueNormalizedAbsoluteValue F) p hπ
        (residueNormalizedAbsoluteValue_of_ord_one F (ord_uniformizer F)) hunit a
    rw [← show (a : F) = x from rfl, LinearHaarScaling.Internal.absE_units, h]
    rfl
  let q := (residueCardinality F : ℝ)
  have hq : 1 < q := by
    dsimp [q]
    exact_mod_cast residueCardinality_gt_one F
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hϖPos : 0 < ‖ϖ‖ := norm_pos_iff.mpr hϖ0
  have hϖLt : ‖ϖ‖ < 1 := by
    rw [← norm_one (α := F), lt_iff_not_ge, LocalGalois.localNormedField_le, map_one]
    exact not_le.mpr hπ.1
  let r := Real.logb ‖ϖ‖ q⁻¹
  have hr : 0 < r := div_pos_of_neg_of_neg
    (Real.log_neg (inv_pos.mpr hq0) (inv_lt_one_of_one_lt₀ hq)) (Real.log_neg hϖPos hϖLt)
  have hrϖ : ‖ϖ‖ ^ r = q⁻¹ :=
    Real.rpow_logb hϖPos hϖLt.ne (inv_pos.mpr hq0)
  refine ⟨habv, r, hr, fun x => ?_⟩
  by_cases hx : x = 0
  · rw [hx, habv, map_zero, norm_zero, Real.zero_rpow hr.ne']
  obtain ⟨n, hn⟩ := hπ.2 x hx
  have hv : v x = v (ϖ ^ n) := hn.trans (map_zpow₀ v ϖ n).symm
  have hNorm : ‖x‖ = ‖ϖ ^ n‖ := by
    exact le_antisymm ((LocalGalois.localNormedField_le F _ _).mpr hv.le)
      ((LocalGalois.localNormedField_le F _ _).mpr hv.ge)
  rw [LinearHaarScaling.Internal.absE_eq_of_val_eq hv, habv, map_zpow₀,
    residueNormalizedAbsoluteValue_of_ord_one F (ord_uniformizer F), hNorm, norm_zpow,
    ← Real.rpow_zpow_comm (norm_nonneg ϖ), hrϖ]

end Langlands.HarmonicAnalysis
