import Langlands.Shimura.PEL.HarrisBasicTraceExpansionReduction
import Langlands.Shimura.PEL.HarrisBiFiniteTestReduction
import Langlands.Shimura.PEL.HarrisIntegralTraceExtensionReduction
import Langlands.Shimura.PEL.HarrisLeftFiniteCentralAverage

/-! # Restriction of the Harris basic trace expansion to centrally covariant bi-finite tests -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Analysis.OperatorIdeals
open Langlands.FiniteVectors Langlands.FunctionAction
open Langlands.Shimura.ClozelRealPlace (IsBiFinite)

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → F →+* ℂ} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K∞" => D.archimedeanCentralizer C
local notation "Z𝔤" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra)

private theorem isLeftCompactFinite_of_isBiFinite {f : G → ℂ}
    (hf : IsBiFinite K∞ f) : IsLeftCompactFinite D C f := by
  let S := Submodule.span ℂ (Set.range fun k : K∞ × K∞ => fun g : G => f (k.1.val * g * k.2.val))
  let : FiniteDimensional ℂ S := hf
  change FiniteDimensional ℂ (orbitSpan (functionRepresentation K∞ G) f)
  refine Submodule.finiteDimensional_of_le (S₂ := S) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  exact Submodule.subset_span ⟨(k⁻¹, 1), by ext g; simp [Subgroup.smul_def]⟩

private theorem exists_centrallyCovariant_biFinite_trace {χ : Subgroup.center G →* ℂˣ}
    (hχ : Continuous χ) (f : TestFunction σ χ) (hf : IsLeftCompactFinite D C f.toFun) :
    ∃ f' : TestFunction σ χ, IsCentrallyCovariant D f' ∧ IsBiFinite K∞ f'.toFun ∧
      ∀ (μ : Measure G₁) [IsHaarMeasure μ] (P : RealRepresentation.{u,v,w,h} D C),
        HasCentralCharacter σ P.linearAction χ⁻¹ →
        ∀ z : ℂ, P.HasTrace μ f'.toFun z ↔ P.HasTrace μ f.toFun z := by
  obtain ⟨f₀, hcov, hfinite, havg⟩ := harrisLeftFiniteCentralAverage.{u,v,w,h} D C χ hχ f hf
  obtain ⟨f', hbi, hcov', hconv⟩ := harrisBiFiniteTestReduction.{u,v,w,h} D C χ f₀ hfinite
  refine ⟨f', hcov' hcov, hbi, fun μ _ P hP z => (hconv μ P hP z).trans ?_⟩
  rw [hasTrace_iff_integratedTestFunction, hasTrace_iff_integratedTestFunction, havg μ P hP]

private theorem BasicTraceFamily.trace_eq_of_hasTrace_iff
    {χ : Subgroup.center G →* ℂˣ} {μ : Measure G₁} [IsHaarMeasure μ]
    (B : BasicTraceFamily.{u,v,w,h} D C χ μ) {f f' : TestFunction σ χ}
    (hf : IsLeftCompactFinite D C f.toFun) (hf' : IsLeftCompactFinite D C f'.toFun)
    (htrace : ∀ (P : RealRepresentation.{u,v,w,h} D C),
      HasCentralCharacter σ P.linearAction χ⁻¹ →
      ∀ z : ℂ, P.HasTrace μ f'.toFun z ↔ P.HasTrace μ f.toFun z)
    (ν : Fin B.dim → ℂ) : B.trace f' ν = B.trace f ν := by
  apply sub_eq_zero.mp
  refine eq_zero_of_differentiable_of_imaginary_off_finite B.dim_pos
    ((B.differentiable_trace f' hf').sub (B.differentiable_trace f hf))
    (S := ∅) Set.finite_empty (fun t _ => ?_) ν
  let c (k : Fin (B.length t)) := operatorTrace ((B.constituent t k).integratedTestFunction μ f)
  have hc (k : Fin (B.length t)) : (B.constituent t k).HasTrace μ f.toFun (c k) :=
    (hasTrace_iff_integratedTestFunction D C (B.constituent t k) μ f _).mpr
      ⟨isTraceClass_integratedTestFunction_of_isFiniteVector D C f _ μ
        (B.hasCentralCharacter_constituent t k) hf, rfl⟩
  have hc' (k : Fin (B.length t)) : (B.constituent t k).HasTrace μ f'.toFun (c k) :=
    (htrace (B.constituent t k) (B.hasCentralCharacter_constituent t k) (c k)).mpr (hc k)
  simp only [Pi.sub_apply, B.trace_imaginary f' hf' t c hc', B.trace_imaginary f hf t c hc, sub_self]

/-- The data for the basic trace expansion, with the integrated trace identity on
fully centrally covariant bi-finite tests. -/
def HarrisBiFiniteBasicTraceExpansionDataStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁) [IsHaarMeasure μ],
  ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ →
    ¬ P.IsTempered μ →
    ∃ (m : ℕ) (Q : Fin m → RealRepresentation.{u,v,w,h} D C) (a : Fin m → ℤ)
      (l : ℕ) (B : Fin l → BasicTraceFamily.{u,v,w,h} D C χ μ)
      (ν : (j : Fin l) → Fin (B j).dim → ℂ) (b : Fin l → ℤ),
      (∀ i, (Q i).IsTempered μ ∧ HasCentralCharacter σ (Q i).linearAction χ⁻¹ ∧
        ∀ (z : Z𝔤) (c : ℂ),
          UniversalEnvelopingAlgebra.lift ℂ (Q i).lie z = c • 1 ↔
            UniversalEnvelopingAlgebra.lift ℂ P.lie z = c • 1) ∧
      (∀ j, ∃ (z : Z𝔤) (i : Fin (B j).dim) (p : Polynomial ℂ),
        Function.Injective (fun t : Fin (B j).dim → ℝ => (t i : ℂ)) ∧ 0 < p.natDegree ∧
        ∀ t (k : Fin ((B j).length t)) (c : ℂ),
          UniversalEnvelopingAlgebra.lift ℂ ((B j).constituent t k).lie z = c • 1 →
            p.eval (t i : ℂ) = c) ∧
      ∀ f : TestFunction σ χ, IsCentrallyCovariant D f → IsBiFinite K∞ f.toFun →
        operatorTrace (P.integratedTestFunction μ f) =
          ∑ i, (a i : ℂ) * operatorTrace ((Q i).integratedTestFunction μ f) +
            ∑ j, (b j : ℂ) * (B j).trace f (ν j)

/-- The same expansion data work for every left-finite test. -/
theorem harrisBasicTraceExpansionData_of_biFinite
    (h : HarrisBiFiniteBasicTraceExpansionDataStatement.{u,v,w,h} D C) :
    HarrisBasicTraceExpansionDataStatement.{u,v,w,h} D C := by
  intro χ μ _ P hχ hP
  obtain ⟨m, Q, a, l, B, ν, b, hQ, hB, htrace⟩ := h χ μ P hχ hP
  refine ⟨m, Q, a, l, B, ν, b, hQ, hB, fun f hf => ?_⟩
  obtain ⟨f', hcov, hbi, hpreserve⟩ := exists_centrallyCovariant_biFinite_trace.{u,v,w,h}
    D C (RealRepresentation.continuous_centralCharacter D C P hχ) f hf
  have hfinite := isLeftCompactFinite_of_isBiFinite D C hbi
  have hOperator (R : RealRepresentation.{u,v,w,h} D C)
      (hR : HasCentralCharacter σ R.linearAction χ⁻¹) :
      operatorTrace (R.integratedTestFunction μ f') = operatorTrace (R.integratedTestFunction μ f) := by
    have hc := (hasTrace_iff_integratedTestFunction D C R μ f _).mpr
      ⟨isTraceClass_integratedTestFunction_of_isFiniteVector D C f R μ hR hf, rfl⟩
    exact ((hasTrace_iff_integratedTestFunction D C R μ f' _).mp
      ((hpreserve μ R hR _).mpr hc)).2
  have hQtrace (i : Fin m) := hOperator (Q i) (hQ i).2.1
  have hBtrace (j : Fin l) := (B j).trace_eq_of_hasTrace_iff D C hf hfinite
    (fun R hR z => hpreserve μ R hR z) (ν j)
  simpa only [hOperator P hχ, hQtrace, hBtrace] using htrace f' hcov hbi

end Langlands.Shimura.KottwitzReal
