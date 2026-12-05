import Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs
import Langlands.Shimura.PEL.HarrisCentralAverage
import Langlands.Shimura.PEL.HarrisKottwitzRepresentationEquivalence
import Langlands.Analysis.OperatorTraceProof
import Langlands.Analysis.TraceClassIdealProof

/-! # Signed pseudo-coefficients from the Clozel–Delorme input

The centrally covariant signed pseudo-coefficients of the Harris similitude group follow from
the Clozel–Delorme pseudo-coefficients on the tempered spectrum and the extension of
integral traces at the dual infinitesimal character to all irreducible admissible
representations. The sign `(-1)^(n-1)` is a scalar factor, and covariance under the whole real
centre comes from averaging over the compact centre. -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.FiniteVectors Langlands.Analysis.OperatorIdeals

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open scoped Classical

universe u v w a h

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

variable {D C} in
/-- Traces scale with the test function: if the integrated operator of `f` is trace class
with trace `c`, that of `a f` is `a` times it, with trace `a c`. -/
theorem RealRepresentation.HasTrace.const_smul {P : RealRepresentation.{u,v,w,h} D C}
    {μ : Measure G₁} {f : G → ℂ} {c : ℂ} (hf : P.HasTrace μ f c) (a : ℂ) :
    P.HasTrace μ (a • f) (a * c) := by
  obtain ⟨T, hT, hTc, hx⟩ := hf
  refine ⟨a • T, isTraceClass_smul a T hT, by rw [operatorTrace_smul a T hT, hTc],
    fun x => ?_⟩
  obtain ⟨hint, hTx⟩ := hx x
  have heq : (fun g : G₁ => (a • f) (g : G) • P.action g x) =
      fun g : G₁ => a • (f g • P.action g x) := by
    funext g
    rw [Pi.smul_apply, smul_eq_mul, mul_smul]
  rw [heq]
  exact ⟨hint.smul a, by rw [_root_.smul_apply, hTx, integral_smul]⟩

variable {D} in
/-- The scalar multiple `a f` of a test function. -/
def scaledTestFunction {χ : Subgroup.center G →* ℂˣ} (a : ℂ) (f : TestFunction σ χ) :
    TestFunction σ χ where
  toFun := a • f.toFun
  smooth := f.smooth.const_smul a
  compact := by
    have h := f.compact.mul_left (f := fun _ : G₁ => a)
    convert h using 1
  equivariant r g := by
    simp only [Pi.smul_apply, smul_eq_mul, f.equivariant r g]
    ring

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The Clozel–Delorme pseudo-coefficients and the extension of integral traces from the
tempered spectrum together give the centrally covariant signed pseudo-coefficients. -/
def HarrisPseudoCoefficientExistenceReductionStatement [FiniteDimensional L W] : Prop :=
  HarrisDiscreteSeriesPseudoCoefficientStatement.{u,v,w,h} D C →
  HarrisIntegralTraceExtensionStatement.{u,v,w,a,h} D C ρ →
  HarrisPseudoCoefficientExistenceStatement.{u,v,w,a,h} D C ρ

/-- **Signed pseudo-coefficients from the two inputs.** Multiply the Clozel–Delorme
pseudo-coefficient of a packet member by `(-1)^(n-1)`; its tempered traces are then integral and
vanish off the dual infinitesimal character, so the extension input applies; averaging over the
compact centre against `χ⁻¹` makes it covariant under the whole real centre and keeps every
trace on representations with central character `χ⁻¹`. -/
theorem harrisPseudoCoefficientExistenceReduction [FiniteDimensional L W] :
    HarrisPseudoCoefficientExistenceReductionStatement.{u,v,w,a,h} D C ρ := by
  intro hA hB hirr χ hχ μ hμ P₀ hP₀
  obtain ⟨hds, hcc, hinf⟩ := hP₀
  obtain ⟨f, hfin, htr⟩ := hA χ μ hμ P₀ hds hcc
  let s : ℂ := (-1 : ℂ) ^ (n - 1)
  let f₁ : TestFunction σ χ := scaledTestFunction s f
  have hf₁fin : IsLeftCompactFinite D C f₁.toFun := hfin.smul s
  have htr₁ : ∀ P : RealRepresentation.{u,v,w,h} D C,
      HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ →
      P.HasTrace μ f₁.toFun (if P.IsEquivalent P₀ then s else 0) := by
    intro P hP hPt
    have h := (htr P hP hPt).const_smul s
    by_cases hPe : P.IsEquivalent P₀
    · rw [ite_eq_left hPe] at h ⊢
      rwa [mul_one] at h
    · rw [ite_eq_right hPe] at h ⊢
      rwa [mul_zero] at h
  have htemp : ∀ P : RealRepresentation.{u,v,w,h} D C,
      HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ →
      HasIntegralDualTraces D C ρ μ f₁.toFun P := by
    intro P hP hPt
    have h := htr₁ P hP hPt
    by_cases hPe : P.IsEquivalent P₀
    · rw [ite_eq_left hPe] at h
      refine ⟨fun hn => absurd ((hPe.hasDualInfinitesimalCharacter_iff ρ).mpr hinf) hn,
        fun _ => ⟨(-1) ^ (n - 1), ?_⟩⟩
      push_cast
      exact h
    · rw [ite_eq_right hPe] at h
      exact ⟨fun _ => h, fun _ => ⟨0, by rw [Int.cast_zero]; exact h⟩⟩
  have hall := hB hirr χ hχ μ hμ f₁ hf₁fin htemp
  obtain ⟨f', hcov, hiff⟩ := exists_centrallyCovariant_average D C
    (continuous_coefficientCharacter D ρ hirr χ hχ) f₁
  refine ⟨f', hcov, fun P hP hPt => (hiff μ hμ P hP _).mpr (htr₁ P hP hPt), fun P hP => ?_⟩
  obtain ⟨h₁, h₂⟩ := hall P hP
  refine ⟨fun hn => (hiff μ hμ P hP 0).mpr (h₁ hn), fun hd => ?_⟩
  obtain ⟨z, hz⟩ := h₂ hd
  exact ⟨z, (hiff μ hμ P hP _).mpr hz⟩

end Langlands.Shimura.KottwitzReal
