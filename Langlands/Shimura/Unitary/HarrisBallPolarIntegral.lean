import Langlands.Shimura.Unitary.HarrisBallCartan
import Langlands.Shimura.Unitary.HarrisBallRadialMeasure

/-! # Polar integration on the Harris unitary group -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Shimura

/-- The radial measure on the positive split ray, with angular mass omitted. -/
def harrisBallRadialMeasure (m : ℕ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun t => ENNReal.ofReal (harrisBallRadialDensity m t)

theorem lintegral_harrisBallRadialMeasure (m : ℕ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t, F t ∂harrisBallRadialMeasure m =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (harrisBallRadialDensity m t) * F t := by
  have hd : Measurable (fun t => ENNReal.ofReal (harrisBallRadialDensity m t)) := by
    unfold harrisBallRadialDensity
    fun_prop
  exact lintegral_withDensity_eq_lintegral_mul _ hd hF

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G" => HarrisUnitaryGroup (r + 2) I d
local notation "K" => harrisUnitaryCompact (r + 2) I d
local notation "B" => HarrisNegativeBall (r + 1)

variable [MeasurableSpace (HarrisUnitaryGroup (r + 2) I d)]
  [BorelSpace (HarrisUnitaryGroup (r + 2) I d)]
  [MeasurableSpace (harrisUnitaryCompact (r + 2) I d)]
  [BorelSpace (harrisUnitaryCompact (r + 2) I d)]

/-- Haar integration of compact bi-invariant functions reduces to integration along
the positive split ray with the radial density of the ball. -/
theorem exists_harrisBallBoost_lintegral (μ : Measure G) [μ.IsHaarMeasure]
    (η : Measure K) [η.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ f : G → ℝ≥0∞, Measurable f →
      (∀ (k₁ k₂ : K) (g : G), f ((k₁ : G) * g * (k₂ : G)) = f g) →
      ∫⁻ g, f g ∂μ = c *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (harrisBallRadialDensity (r + 1) t) *
          f (harrisBallBoost I d r t) := by
  let : CompactSpace K := compactSpace_harrisUnitaryCompact (r + 2) I d
  obtain ⟨cG, hcG, hG⟩ := exists_harrisBallHaar_lintegral μ η
  obtain ⟨cB, hcB, hcBtop, hB⟩ := exists_harrisBallRadius_lintegral (Nat.succ_pos r)
  have hη : 0 < η univ := Measure.measure_univ_pos.mpr (NeZero.ne η)
  have hηtop : η univ < ⊤ := isCompact_univ.measure_lt_top
  have hcG' : 0 < (cG : ℝ≥0∞) := by exact_mod_cast hcG
  refine ⟨(cG : ℝ≥0∞) * η univ * cB, CanonicallyOrderedAdd.mul_pos.mpr
    ⟨CanonicallyOrderedAdd.mul_pos.mpr ⟨hcG', hη⟩, hcB⟩,
    ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hηtop) hcBtop, ?_⟩
  intro f hf hbi
  let F (t : ℝ) := f (harrisBallBoost I d r t)
  have hF : Measurable F := hf.comp continuous_harrisBallBoost.measurable
  have hsection (z : B) (k : K) :
      f (harrisBallSection I d z * (k : G)) = F (harrisBallRadius z) := by
    obtain ⟨k₁, k₂, hk⟩ :=
      exists_harrisBallSection_eq_compact_mul_boost_mul_compact (I := I) (d := d) z
    rw [hk, mul_assoc ((k₁ : G) * _), ← Subgroup.coe_mul]
    exact hbi k₁ (k₂ * k) _
  calc
    (∫⁻ g, f g ∂μ) = cG •
        (∫⁻ z : B, η univ * F (harrisBallRadius z) ∂ballMeasureOnSubtype (r + 1)) := by
      rw [hG f hf]
      congr 1
      refine lintegral_congr fun z => ?_
      simp_rw [hsection z, lintegral_const, mul_comm (F (harrisBallRadius z))]
    _ = (cG : ℝ≥0∞) * η univ *
        (∫⁻ z : B, F (harrisBallRadius z) ∂ballMeasureOnSubtype (r + 1)) := by
      rw [lintegral_const_mul' _ _ hηtop.ne, ENNReal.smul_def, smul_eq_mul, mul_assoc]
    _ = _ := by rw [hB F hF, ← mul_assoc]

omit [MeasurableSpace (harrisUnitaryCompact (r + 2) I d)]
  [BorelSpace (harrisUnitaryCompact (r + 2) I d)] in
/-- The polar integral expressed using the radial measure. -/
theorem exists_harrisBallBoost_lintegral_radialMeasure (μ : Measure G) [μ.IsHaarMeasure] :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ f : G → ℝ≥0∞, Measurable f →
      (∀ (k₁ k₂ : K) (g : G), f ((k₁ : G) * g * (k₂ : G)) = f g) →
      ∫⁻ g, f g ∂μ = c *
        ∫⁻ t, f (harrisBallBoost I d r t) ∂harrisBallRadialMeasure (r + 1) := by
  let : CompactSpace K := compactSpace_harrisUnitaryCompact (r + 2) I d
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  obtain ⟨c, hc, hctop, h⟩ := exists_harrisBallBoost_lintegral μ Measure.haar
  refine ⟨c, hc, hctop, fun f hf hbi => ?_⟩
  rw [lintegral_harrisBallRadialMeasure _ (F := fun t => f (harrisBallBoost I d r t))
    (hf.comp continuous_harrisBallBoost.measurable)]
  exact h f hf hbi

end Langlands.Shimura
