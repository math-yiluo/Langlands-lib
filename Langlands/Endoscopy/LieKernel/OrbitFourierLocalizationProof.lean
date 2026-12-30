import Langlands.Endoscopy.LieKernel.OrbitDensityBoundReduction
import Langlands.Endoscopy.LieKernel.OrbitPhaseAverage

/-! # Fourier localization along regular orbits -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.OrbitPhase

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.Lie Weighted
open Weighted.RationalLie HarmonicAnalysis Filter _root_.Topology MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 9000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
local instance : CompleteSpace F := LocalGalois.localNormedField_complete F

omit [CharZero F] in
/-- Use the same power for the coordinate norm and the normalized absolute value.
No comparison of their normalizations is needed. -/
private theorem scale (d : F) (hd : d ≠ 0) (m : ℕ) :
    ∃ a : Fˣ, ‖((a⁻¹ : Fˣ) : F)‖ = (min 1 (‖d‖ ^ m)) ^ 2 ∧
      Real.log (LocalField.residueNormalizedAbsoluteValue F (a : F)) ≤
        (1 + ((m * 2 : ℕ) : ℝ)) * max 1 (-Real.log (LocalField.residueNormalizedAbsoluteValue F d)) := by
  by_cases h : 1 ≤ ‖d‖ ^ m
  · refine ⟨1, by simp [min_eq_left h], ?_⟩
    rw [Units.val_one, map_one, Real.log_one]
    positivity
  let a := ((Units.mk0 d hd) ^ (m * 2))⁻¹
  refine ⟨a, ?_, ?_⟩
  · rw [min_eq_right (le_of_not_ge h)]
    simp only [a, inv_inv, Units.val_pow_eq_pow_val, Units.val_mk0, norm_pow, pow_mul]
  · simp only [a, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0, map_inv₀,
      map_pow, Real.log_inv, Real.log_pow, ← mul_neg]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (zero_le_one.trans (le_max_left _ _)))

theorem orbitFourierLocalization : OrbitFourierLocalizationStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG ψ P Y L hY hL
  have : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  let e := coordinateEquiv (finiteCoordinates G) F
  have he : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  obtain ⟨C,m,hC,hcomm⟩ := commutator_bound (finiteCoordinates G) hG Y L hY hL
  obtain ⟨ε,A,hε,hA,hshift⟩ := phase_shift hG P L hL
  have hC0 := zero_lt_one.trans_le hC
  let B := e.symm '' Metric.closedBall 0 (A * C ^ 2)
  refine ⟨B, 1 + ((m * 2 : ℕ) : ℝ), 1, (isCompact_closedBall _ _).image he,
    le_add_of_nonneg_right (Nat.cast_nonneg _), fun z hzL hz V hV => ?_⟩
  let d := min 1 (‖lieDiscriminant F z‖ ^ m)
  have hd : 0 < d := lt_min zero_lt_one (pow_pos (norm_pos_iff.mpr hz.1) _)
  let r := d / C
  have hr : 0 < r := div_pos hd hC0
  have hr1 : r ≤ 1 := (div_le_one hC0).mpr ((min_le_left _ _).trans hC)
  obtain ⟨f,h,hf,hf1,hh,hsupp,hJ,hinv⟩ := exists_test_average hG P z hz V hV _ (mul_pos hε hr)
  refine ⟨f, h, hf, hf1, hh, fun v hv => ⟨(hsupp v hv).1, (hsupp v hv).2.1⟩,
    fun y hy hyreg => ⟨hJ y hyreg, fun g hg => ?_⟩⟩
  let w := g⁻¹ • y
  have hcomm' : r * ‖e w‖ ≤ 1 + ‖e ⁅z,w⁆‖ := by
    unfold r
    rw [div_mul_eq_mul_div, div_le_iff₀ hC0, mul_comm _ C]
    exact hcomm z hzL hz y hy g⁻¹
  have hw : r ^ 2 * ‖e w‖ ≤ A := by
    by_contra! hbad
    obtain ⟨k, hiso, hk, ζ, hζ, hphase⟩ := hshift z hzL hz w r hr hr1 hcomm' hbad
    exact hg (hat_zero P h w k (hinv k ⟨hiso, hk⟩) ζ hζ fun v hv => hphase v (hsupp v hv).2.2)
  obtain ⟨a,ha,hlog⟩ := scale _ hz.1 m
  refine ⟨a, ⟨e (a⁻¹ • w), ?_, e.symm_apply_apply _⟩, by rwa [pow_one]⟩
  rw [Metric.mem_closedBall, dist_zero_right, Units.smul_def, map_smul, norm_smul, ha]
  unfold r at hw
  rwa [div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hC0 2)] at hw

end Langlands.Endoscopy.LieKernel.OrbitPhase
