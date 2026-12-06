import Langlands.Analysis.OperatorTraceFiniteCompression
import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientModelReduction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Character pairings from finite-dimensional compressions -/

noncomputable section

open Algebra Filter MeasureTheory MeasureTheory.Measure NumberField
open Langlands.Analysis.OperatorIdeals
open scoped BigOperators InnerProductSpace Topology

set_option autoImplicit false
set_option quotPrecheck false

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
local notation "G₁" => ↥(normOne σ)

/-- Uniformly bounded cutoffs with a common finite-dimensional image give a
character pairing as a sum of diagonal coefficient pairings. -/
def HarrisNormOneCoefficientCutoffPairingStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁) [IsFiniteMeasureOnCompacts μ],
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (Θ : G → ℂ),
    P.IsRegularCharacterFunction μ χ Θ →
  ∀ (b : G₁ → ℂ) (η : ℕ → G₁ → ℂ) (f : ℕ → TestFunction σ χ)
    (M : Submodule ℂ P.Space) (m : ℕ) (e : OrthonormalBasis (Fin m) ℂ M) (B : ℝ),
    (∀ j g, (f j).toFun g.val = η j g * b g) →
    (∀ j g, ‖η j g‖ ≤ B) →
    (∀ g, Tendsto (fun j => η j g) atTop (𝓝 1)) →
    (∀ j x, P.integratedTestFunction μ (f j) x ∈ M) →
    let a (i : Fin m) (g : G₁) := ⟪(e i : P.Space), P.action g.val (e i : P.Space)⟫_ℂ
    Integrable (fun g : G₁ => b g * Θ g.val) μ →
    (∀ i, Integrable (fun g => b g * a i g) μ) →
    (∫ g : G₁, b g * Θ g.val ∂μ) = ∑ i, ∫ g, b g * a i g ∂μ

theorem harrisNormOneCoefficientCutoffPairing :
    HarrisNormOneCoefficientCutoffPairingStatement.{u,v,w,h} D C := by
  intro χ μ hμ P Θ hΘ b η f M m e B hf hB hη hM a hΘint haint
  let : IsFiniteMeasureOnCompacts μ := hμ
  let : FiniteDimensional ℂ M := e.toBasis.finiteDimensional_of_finite
  let : CompleteSpace M := FiniteDimensional.complete ℂ M
  have hdiag (j : ℕ) (i : Fin m) :
      Integrable (fun g : G₁ => (f j).toFun g.val * a i g) μ ∧
      (∫ g : G₁, (f j).toFun g.val * a i g ∂μ) =
        ⟪(e i : P.Space), P.integratedTestFunction μ (f j) (e i : P.Space)⟫_ℂ := by
    let L := innerSL ℂ (e i : P.Space)
    have hv := integrable_testFunction_action D C P μ (f j) (e i : P.Space)
    have hLi := L.integrable_comp hv
    have hL := L.integral_comp_comm hv
    exact ⟨by simpa only [L, a, innerSL_apply_apply, inner_smul_right] using hLi,
      by simpa only [L, a, innerSL_apply_apply, inner_smul_right,
        P.integratedTestFunction_apply] using hL⟩
  have htrace (j : ℕ) :
      (∫ g : G₁, (f j).toFun g.val * Θ g.val ∂μ) =
        ∑ i, ∫ g : G₁, (f j).toFun g.val * a i g ∂μ := by
    let T := P.integratedTestFunction μ (f j)
    let p := T.codRestrict M (hM j)
    have hT : M.subtypeL.comp p = T := ContinuousLinearMap.ext fun _ => rfl
    calc
      _ = operatorTrace T :=
        ((hasTrace_iff_integratedTestFunction D C P μ (f j) _).mp (hΘ.2.2 (f j)).2).2.symm
      _ = operatorTrace (p.comp M.subtypeL) :=
        hT ▸ (operatorTrace_finite_compression M.subtypeL p).2
      _ = ∑ i, ⟪e i, (p.comp M.subtypeL) (e i)⟫_ℂ :=
        operatorTrace_eq_sum_diagonal e _
      _ = _ := Finset.sum_congr rfl fun i _ => (hdiag j i).2.symm
  have hlim (q : G₁ → ℂ) (hq : Integrable (fun g => b g * q g) μ)
      (hmeas : ∀ j, AEStronglyMeasurable (fun g : G₁ => (f j).toFun g.val * q g) μ) :
      Tendsto (fun j => ∫ g : G₁, (f j).toFun g.val * q g ∂μ) atTop
        (𝓝 (∫ g : G₁, b g * q g ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun g => B * ‖b g * q g‖)
      hmeas (hq.norm.const_mul B) (fun j => .of_forall fun g => ?_) (.of_forall fun g => ?_)
    · rw [hf j g, mul_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_right (hB j g) (norm_nonneg _)
    · have hconst : Tendsto (fun _ : ℕ => b g * q g) atTop (𝓝 (b g * q g)) :=
        tendsto_const_nhds
      simpa only [hf, mul_assoc, one_mul] using (hη g).mul hconst
  have hleft := hlim (fun g => Θ g.val) hΘint fun j => (hΘ.2.2 (f j)).1.aestronglyMeasurable
  have hright := tendsto_finsetSum Finset.univ fun i _ =>
    hlim (a i) (haint i) fun j => (hdiag j i).1.aestronglyMeasurable
  rw [← funext htrace] at hright
  exact tendsto_nhds_unique hleft hright

end Langlands.Shimura.KottwitzReal
