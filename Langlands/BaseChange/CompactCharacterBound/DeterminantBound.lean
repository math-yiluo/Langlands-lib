import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Langlands.HarmonicAnalysis.LinearHaarScaling

/-! # Determinants of norm-bounded endomorphisms over a nonarchimedean local field -/

noncomputable section

namespace Langlands.BaseChange.CompactCharacterBound

open MeasureTheory MeasureTheory.Measure Metric Module Langlands.HarmonicAnalysis
open scoped NNReal ENNReal

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- **Determinant of a contraction.** For the norm of `F` given by its valuation, an
endomorphism `T` of a finite-dimensional normed `F`-space with `‖T x‖ ≤ ‖x‖` for all `x` has
`|det T|_F ≤ 1`. -/
theorem residueNormalizedAbsoluteValue_det_le_one :
    letI : NontriviallyNormedField F := LocalGalois.localNormedField F
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
      (T : V →ₗ[F] V), (∀ x, ‖T x‖ ≤ ‖x‖) →
        LocalField.residueNormalizedAbsoluteValue F (LinearMap.det T) ≤ 1 := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  intro V _ _ _ T hT
  by_cases hdet : LinearMap.det T = 0
  · rw [hdet, map_zero]
    exact zero_le_one
  have hunit : IsUnit (LinearMap.det T) := isUnit_iff_ne_zero.mpr hdet
  let e : V ≃ₗ[F] V := LinearMap.equivOfIsUnitDet hunit
  have he (x : V) : e x = T x := LinearMap.equivOfIsUnitDet_apply hunit x
  have : CompleteSpace F := LocalGalois.localNormedField_complete F
  have : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : ProperSpace V := FiniteDimensional.proper F V
  have : IsModuleTopology F V := isModuleTopologyOfFiniteDimensional
  borelize V
  let μ : Measure V := addHaar
  let B : Set V := closedBall 0 1
  have hB0 : μ B ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  have hBtop : μ B ≠ ⊤ := (isCompact_closedBall (0 : V) 1).measure_lt_top.ne
  have hsub : B ⊆ e ⁻¹' B := by
    intro x hx
    simp only [B, Set.mem_preimage, mem_closedBall, dist_zero_right, he] at hx ⊢
    exact (hT x).trans hx
  have hcont : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hmap := map_linearEquiv_addHaar μ e
  have hle : μ B ≤ ((distribHaarChar F (LinearEquiv.det e))⁻¹ : ℝ≥0∞) * μ B := by
    calc μ B ≤ μ (e ⁻¹' B) := measure_mono hsub
      _ = μ.map e B := (Measure.map_apply hcont.measurable measurableSet_closedBall).symm
      _ = _ := by
        rw [hmap, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_inv]
        exact (distribHaarChar_pos (A := F) (g := LinearEquiv.det e)).ne'
  have hone : (1 : ℝ≥0∞) ≤ ((distribHaarChar F (LinearEquiv.det e))⁻¹ : ℝ≥0∞) := by
    have h := hle
    rw [← one_mul (μ B)] at h
    rw [one_mul] at h
    exact (ENNReal.mul_le_mul_iff_left hB0 hBtop).mp (by simpa using h)
  have hχ : distribHaarChar F (LinearEquiv.det e) ≤ 1 := by
    rw [ENNReal.one_le_inv, ENNReal.coe_le_one_iff] at hone
    exact hone
  have hdetE : ((LinearEquiv.det e : Fˣ) : F) = LinearMap.det T := by
    rw [LinearEquiv.coe_det]
    congr 1
    ext x
    exact he x
  rw [← hdetE, ← HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue]
  exact_mod_cast hχ

/-- **Determinant of a norm-bounded endomorphism.** If `‖T x‖ ≤ ‖c‖ ‖x‖` for all `x`, with
`c ≠ 0` in `F`, then `|det T|_F ≤ |c|_F ^ d`, `d` the dimension. -/
theorem residueNormalizedAbsoluteValue_det_le :
    letI : NontriviallyNormedField F := LocalGalois.localNormedField F
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
      (T : V →ₗ[F] V) (c : F), c ≠ 0 → (∀ x, ‖T x‖ ≤ ‖c‖ * ‖x‖) →
        LocalField.residueNormalizedAbsoluteValue F (LinearMap.det T) ≤
          LocalField.residueNormalizedAbsoluteValue F c ^ finrank F V := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  intro V _ _ _ T c hc hT
  have h := residueNormalizedAbsoluteValue_det_le_one (F := F) (c⁻¹ • T) (by
    intro x
    rw [LinearMap.smul_apply, norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hc)]
    exact hT x)
  rw [LinearMap.det_smul, map_mul, map_pow, map_inv₀] at h
  have hpos : 0 < LocalField.residueNormalizedAbsoluteValue F c ^ finrank F V :=
    pow_pos ((LocalField.residueNormalizedAbsoluteValue F).pos hc) _
  rw [inv_pow, inv_mul_le_iff₀ hpos, mul_one] at h
  exact h

/-- The bound of `residueNormalizedAbsoluteValue_det_le` made uniform in the dimension: for
`d ≤ D`, `|det T|_F ≤ max(1, |c|_F)^D`. -/
theorem residueNormalizedAbsoluteValue_det_le_max :
    letI : NontriviallyNormedField F := LocalGalois.localNormedField F
    ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
      (T : V →ₗ[F] V) (c : F) (D : ℕ), c ≠ 0 → finrank F V ≤ D → (∀ x, ‖T x‖ ≤ ‖c‖ * ‖x‖) →
        LocalField.residueNormalizedAbsoluteValue F (LinearMap.det T) ≤
          max 1 (LocalField.residueNormalizedAbsoluteValue F c) ^ D := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  intro V _ _ _ T c D hc hD hT
  refine (residueNormalizedAbsoluteValue_det_le (F := F) T c hc hT).trans ?_
  calc LocalField.residueNormalizedAbsoluteValue F c ^ finrank F V
      ≤ max 1 (LocalField.residueNormalizedAbsoluteValue F c) ^ finrank F V :=
        pow_le_pow_left₀ ((LocalField.residueNormalizedAbsoluteValue F).nonneg c)
          (le_max_right _ _) _
    _ ≤ max 1 (LocalField.residueNormalizedAbsoluteValue F c) ^ D :=
        pow_le_pow_right₀ (le_max_left _ _) hD

end Langlands.BaseChange.CompactCharacterBound
