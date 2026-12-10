import Langlands.HarmonicAnalysis.PadicRectangularHaarScalingProof
import Langlands.Representation.RankinSelberg.GeneralLinearUnimodularity
import Langlands.Representation.RankinSelberg.RankOneMatrixFunctionalEquationComparisonGLDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Real determinant density and Haar invariance

The density \(|\det|^{-n}\) makes additive matrix measure left invariant on
the invertible locus. The modular character is trivial, giving right invariance.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal

namespace Langlands.GodementJacquet

open Langlands.GeneralLinear Langlands.RankinSelberg.GLDeterminantDensity

variable (n : ℕ)
local notation "M" => Matrix (Fin n) (Fin n) ℝ
local notation "G" => GeneralLinear n ℝ

local instance realMatrixHaarGLMeasurable : MeasurableSpace G := borel _
local instance realMatrixHaarGLBorel : BorelSpace G := ⟨rfl⟩

/-- The real determinant-weighted restriction is left Haar and right invariant. -/
def RealMatrixHaarFor : Prop :=
  ∀ (μ : Measure M) [μ.IsAddHaarMeasure],
    let η := weightedRestriction n (nnnormHom : ℝ →*₀ ℝ≥0) μ
    η.IsHaarMeasure ∧ η.IsMulRightInvariant

theorem realMatrixHaar : RealMatrixHaarFor n := by
  intro μ hμ η
  have : LocallyCompactSpace M := inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
  have : SecondCountableTopology M :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℝ))
  have hOpen := Langlands.RankinSelberg.isOpenEmbedding_generalLinear_val (K := ℝ) n
  have : LocallyCompactSpace G := hOpen.locallyCompactSpace
  have : SecondCountableTopology G := hOpen.isInducing.secondCountableTopology
  have hscale {a : ℝ} (ha : a ≠ 0) :
      (volume : Measure ℝ).map (fun x => a * x) = ‖a‖₊⁻¹ • (volume : Measure ℝ) := by
    change (volume : Measure ℝ).map (fun x => a • x) = _
    rw [Measure.map_addHaar_smul volume ha, Module.finrank_self, pow_one, abs_inv]
    rw [← Real.norm_eq_abs, ← coe_nnnorm, ← NNReal.coe_inv, ENNReal.ofReal_coe_nnreal]
    rfl
  have hη : η.IsHaarMeasure := by
    apply weightedRestriction_isHaar n nnnormHom continuous_nnnorm μ
    intro g
    have h := HarmonicAnalysis.haarMeasure_map_rectangular (volume : Measure ℝ)
      (nnnormHom : ℝ →*₀ ℝ≥0) (fun _ ha => hscale ha) μ g.val (1 : M)
      g.det_ne_zero (by simp)
    simpa only [Matrix.mul_one, Matrix.det_one, map_one, one_pow, mul_one, Fintype.card_fin,
      weight_eq, inv_pow] using h
  have hcentral (a : ℝˣ) :
      Measure.modularCharacter (Matrix.GeneralLinearGroup.scalar (Fin n) a) = 1 := by
    change Measure.modularCharacterFun _ = 1
    rw [Measure.modularCharacterFun_eq_haarScalarFactor η]
    have he : (fun x : G => x * Matrix.GeneralLinearGroup.scalar (Fin n) a) =
        (fun x : G => Matrix.GeneralLinearGroup.scalar (Fin n) a * x) := by
      funext x
      exact (Matrix.GeneralLinearGroup.scalar_commute a x).symm
    have hmap : η.map (fun x => x * Matrix.GeneralLinearGroup.scalar (Fin n) a) = η := by
      rw [he, map_mul_left_eq_self]
    have hf (ν : Measure G) [ν.IsHaarMeasure] (h : ν = η) : ν.haarScalarFactor η = 1 := by
      subst ν
      exact Measure.haarScalarFactor_self η
    exact hf _ hmap
  have htrivial (g : G) : Measure.modularCharacterFun g = 1 :=
    Langlands.RankinSelberg.GeneralLinearUnimodularity.character_eq_one
      Measure.modularCharacter hcentral g
  refine ⟨hη, ⟨fun g => ?_⟩⟩
  have : (η.map (fun x : G => x * g)).Regular :=
    Measure.Regular.map (μ := η) (Homeomorph.mulRight g)
  rw [Measure.isMulLeftInvariant_eq_smul_of_regular (η.map (fun x => x * g)) η,
    ← Measure.modularCharacterFun_eq_haarScalarFactor, htrivial, one_smul]

end Langlands.GodementJacquet
