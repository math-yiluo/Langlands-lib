import Langlands.Shimura.PEL.HarrisKottwitzSmoothExtension
import Langlands.Shimura.PEL.HarrisLeftFiniteCentralAverage
import Langlands.Shimura.PEL.HarrisNormOneLeftInvariantCutoffs
import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientModelReduction
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Local integrability of regular characters on the Harris norm-one group -/

noncomputable section

open Algebra Filter NumberField MeasureTheory MeasureTheory.Measure Set
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ

/-- A regular character that represents the trace on compact tests is locally integrable
on the norm-one group. -/
def HarrisNormOneRegularCharacterLocalIntegrabilityStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁)
    (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    HasCentralCharacter σ P.linearAction χ⁻¹ →
    P.IsRegularCharacterFunction μ χ Θ →
    LocallyIntegrable (fun g : G₁ => Θ g.val) μ

theorem harrisNormOneRegularCharacterLocallyIntegrable :
    HarrisNormOneRegularCharacterLocalIntegrabilityStatement.{u,v,w,h} D C := by
  intro χ μ P Θ hPχ hΘ x
  let _ : Module.Finite ℚ A := D.finite_rat
  let _ : Nontrivial (ℝ ⊗[ℚ] A) := nontrivial_realTensor D
  have hχ : Continuous fun r : ℝˣ => (χ (scalarCentral σ r) : ℂ) :=
    Units.continuous_val.comp ((P.continuous_centralCharacter D C hPχ).comp
      ((continuous_scalarPoint σ).subtype_mk _))
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℝ
    (one_ne_zero : (1 : ℝ ⊗[ℚ] A) ≠ 0)
  let L : (ℝ ⊗[ℚ] A) →ₗ[ℝ] ℝ := (ℓ 1)⁻¹ • ℓ
  have hL : L 1 = 1 := inv_mul_cancel₀ hℓ
  obtain ⟨j, hj⟩ := (harrisNormOneLeftInvariantCutoff_eventually_eq_one D C x).exists
  let η := harrisNormOneLeftInvariantCutoff D C j
  have hη : Continuous η := harrisNormOneLeftInvariantCutoff_continuous D C j
  have hsmooth := harrisNormOneLeftInvariantCutoff_smooth D C j
  have hsupport : HasCompactSupport (fun g : G₁ => (η g : ℂ)) :=
    (harrisNormOneLeftInvariantCutoff_hasCompactSupport D C j).comp_left Complex.ofReal_zero
  let f := TestFunction.ofNormOne σ L hL χ hχ (fun g : G₁ => (η g : ℂ)) hsmooth hsupport
  have hint : Integrable (fun g : G₁ => (η g : ℂ) * Θ g.val) μ := by
    simpa only [f, TestFunction.ofNormOne_apply] using (hΘ.2.2 f).1
  let U := {g : G₁ | (1 / 2 : ℝ) < η g}
  have hU : IsOpen U := isOpen_lt continuous_const hη
  have hx : x ∈ U := by
    change (1 / 2 : ℝ) < η x
    change η x = 1 at hj
    rw [hj]
    norm_num
  have hinv : AEStronglyMeasurable (fun g : G₁ => (η g : ℂ)⁻¹) (μ.restrict U) :=
    ((Complex.continuous_ofReal.comp hη).measurable.inv).aestronglyMeasurable
  have hbound : ∀ᵐ g ∂μ.restrict U, ‖(η g : ℂ)⁻¹‖ ≤ 2 := by
    filter_upwards [ae_restrict_mem hU.measurableSet] with g hg
    change (1 / 2 : ℝ) < η g at hg
    have hpos : 0 < η g := lt_trans (by norm_num) hg
    rw [_root_.norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, inv_eq_one_div,
      div_le_iff₀ hpos]
    linarith
  have hproduct : Integrable (fun g : G₁ => (η g : ℂ)⁻¹ * ((η g : ℂ) * Θ g.val))
      (μ.restrict U) :=
    (hint.integrableOn (s := U)).bdd_mul hinv hbound
  refine ⟨U, hU.mem_nhds hx, hproduct.congr ?_⟩
  filter_upwards [ae_restrict_mem hU.measurableSet] with g hg
  change (1 / 2 : ℝ) < η g at hg
  have hne : (η g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (by linarith))
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

end Langlands.Shimura.KottwitzReal
