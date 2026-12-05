import Langlands.Shimura.PEL.HarrisTemperedTraceRegularOrbitalReduction
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-!
# Haar normalization in norm-one tempered character density

Changing the ambient Haar measure scales the trace functions without changing
their span. Changing the compatible quotient measure scales the orbital integral
by the ratio of the ambient and centralizer Haar factors.
-/

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration Langlands.TraceFormula
open scoped NNReal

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

/-- Trace functions on split-centre covariant tests for an ambient Haar measure. -/
def normOneTemperedTraceFunctions (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁) :
    Set (TestFunction σ χ → ℂ) :=
  {θ | ∃ (P : RealRepresentation.{u,v,w,h} D C) (ξ : Subgroup.center G →* ℂˣ),
    P.IsTempered μ ∧ HasCentralCharacter σ P.linearAction ξ ∧
      (∀ r : positiveRealScalars, ξ (scalarCentral σ r.val) = (χ⁻¹) (scalarCentral σ r.val)) ∧
      ∀ f : TestFunction σ χ, P.HasTrace μ f.toFun (θ f)}

/-- Pointwise approximation of a norm-one orbital integral by tempered traces. -/
def NormOneOrbitalInTemperedTraceClosure (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁)
    (γ : G) (ν : Measure (orbitalQuotient D γ)) : Prop :=
  (fun f : TestFunction σ χ =>
    orbitalIntegral (normalized σ γ) ν (fun g : G₁ => f.toFun g.val)) ∈
      closure (Submodule.span ℂ (normOneTemperedTraceFunctions.{u,v,w,h} D C χ μ) : Set _)

/-- Density for one ambient Haar measure and one compatible quotient measure at
each regular point. The centralizer Haar measures may use any normalization. -/
def HarrisNormOneFixedMeasureTemperedOrbitalDensityStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  ∃ μ : Measure G₁, IsHaarMeasure μ ∧
    ∀ γ : G, IsRegularSemisimple D C γ →
      ∃ (η : Measure (sliceCentralizer D γ)) (ν : Measure (orbitalQuotient D γ)),
        IsHaarMeasure η ∧
          ∃ hr : IsMulRightInvariant η,
            letI := hr
            IsCompatible (sliceCentralizer D γ) μ η ν ∧
              ∀ χ : Subgroup.center G →* ℂˣ, Continuous χ →
                NormOneOrbitalInTemperedTraceClosure.{u,v,w,h} D C χ μ γ ν

private theorem hasTrace_nnreal_smul_measure
    {P : RealRepresentation.{u,v,w,h} D C} {μ : Measure G₁} {f : G → ℂ} {t : ℂ}
    (ht : P.HasTrace μ f t) (a : ℝ≥0) :
    P.HasTrace (a • μ) f (((a : ℝ) : ℂ) * t) := by
  obtain ⟨T, hT, ht, hx⟩ := ht
  let z : ℂ := (a : ℝ)
  refine ⟨z • T, isTraceClass_smul z T hT, ?_, ?_⟩
  · rw [operatorTrace_smul z T hT, ht]
  · intro x
    refine ⟨(hx x).1.smul_measure_nnreal, ?_⟩
    rw [integral_smul_nnreal_measure, NNReal.smul_def,
      RCLike.real_smul_eq_coe_smul (K := ℂ), ← (hx x).2]
    rfl

private theorem span_normOneTemperedTraceFunctions_le_of_smul
    (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁) {a : ℝ≥0} (ha : a ≠ 0) :
    Submodule.span ℂ (normOneTemperedTraceFunctions.{u,v,w,h} D C χ μ) ≤
      Submodule.span ℂ (normOneTemperedTraceFunctions.{u,v,w,h} D C χ (a • μ)) := by
  refine Submodule.span_le.2 ?_
  rintro θ ⟨P, ξ, hP, hξ, hsplit, hθ⟩
  let z : ℂ := (a : ℝ)
  have hz : z ≠ 0 := by
    change ((a : ℝ) : ℂ) ≠ 0
    exact_mod_cast ha
  have hgen : z • θ ∈ normOneTemperedTraceFunctions.{u,v,w,h} D C χ (a • μ) :=
    ⟨P, ξ, ⟨hP.1, fun p hp x y => (hP.2 p hp x y).smul_measure_nnreal⟩,
      hξ, hsplit, fun f => hasTrace_nnreal_smul_measure D C (hθ f) a⟩
  have hscaled := (Submodule.span ℂ
    (normOneTemperedTraceFunctions.{u,v,w,h} D C χ (a • μ))).smul_mem z⁻¹
      (Submodule.subset_span hgen)
  rwa [smul_smul, inv_mul_cancel₀ hz, one_smul] at hscaled

/-- Pointwise density for compatible quotient measures is independent of the
ambient and centralizer Haar normalizations. -/
theorem NormOneOrbitalInTemperedTraceClosure.of_compatible_measures [Module.Finite ℚ A]
    {χ : Subgroup.center G →* ℂˣ} {γ : G}
    {μ₀ μ : Measure G₁} [IsHaarMeasure μ₀] [IsHaarMeasure μ]
    {η₀ η : Measure (sliceCentralizer D γ)} [IsHaarMeasure η₀] [IsHaarMeasure η]
    [IsMulRightInvariant η₀] [IsMulRightInvariant η]
    {ν₀ ν : Measure (orbitalQuotient D γ)}
    (h₀ : IsCompatible (sliceCentralizer D γ) μ₀ η₀ ν₀)
    (h : IsCompatible (sliceCentralizer D γ) μ η ν)
    (hd : NormOneOrbitalInTemperedTraceClosure.{u,v,w,h} D C χ μ₀ γ ν₀) :
    NormOneOrbitalInTemperedTraceClosure.{u,v,w,h} D C χ μ γ ν := by
  let _ : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let _ : T2Space G₁ := t2Space_normOne σ
  let _ : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  have hclosed := isClosed_sliceCentralizer D γ
  let _ : LocallyCompactSpace (sliceCentralizer D γ) := hclosed.locallyCompactSpace
  let _ : SecondCountableTopology (sliceCentralizer D γ) :=
    TopologicalSpace.Subtype.secondCountableTopology (sliceCentralizer D γ : Set G₁)
  let a := haarScalarFactor μ μ₀
  let b := haarScalarFactor η η₀
  have ha : a ≠ 0 := (haarScalarFactor_pos_of_isHaarMeasure μ μ₀).ne'
  have hb : b ≠ 0 := (haarScalarFactor_pos_of_isHaarMeasure η η₀).ne'
  have hμ : μ = a • μ₀ := isMulLeftInvariant_eq_smul μ μ₀
  have hη : η = b • η₀ := isMulLeftInvariant_eq_smul η η₀
  have hs := h₀.smul_eq_smul hclosed h hμ hη
  have hν : ν = (b⁻¹ * a) • ν₀ := by
    rw [← smul_smul, ← hs, smul_smul, inv_mul_cancel₀ hb, one_smul]
  let V := Submodule.span ℂ (normOneTemperedTraceFunctions.{u,v,w,h} D C χ μ)
  have hspan : Submodule.span ℂ (normOneTemperedTraceFunctions.{u,v,w,h} D C χ μ₀) ≤ V := by
    dsimp [V]
    rw [hμ]
    exact span_normOneTemperedTraceFunctions_le_of_smul D C χ μ₀ ha
  let orb (ν' : Measure (orbitalQuotient D γ)) (f : TestFunction σ χ) :=
    orbitalIntegral (normalized σ γ) ν' (fun g : G₁ => f.toFun g.val)
  have hmem : orb ν₀ ∈ V.topologicalClosure := closure_mono hspan hd
  have horb : orb ν = (((b⁻¹ * a : ℝ≥0) : ℝ) : ℂ) • orb ν₀ := by
    funext f
    change orbitalIntegral (normalized σ γ) ν (fun g : G₁ => f.toFun g.val) = _
    rw [hν, DiscreteSeriesSelection.orbitalIntegral_nnreal_smul]
    rfl
  change orb ν ∈ V.topologicalClosure
  rw [horb]
  exact V.topologicalClosure.smul_mem _ hmem

theorem harrisNormOneTemperedOrbitalDensity_of_fixedMeasures
    (h : HarrisNormOneFixedMeasureTemperedOrbitalDensityStatement.{u,v,w,h} D C) :
    HarrisNormOneTemperedOrbitalDensityStatement.{u,v,w,h} D C := by
  obtain ⟨μ₀, hμ₀, hd⟩ := h
  let _ : Module.Finite ℚ A := D.finite_rat
  intro χ hχ μ hμ γ hγ c O
  obtain ⟨η₀, ν₀, hη₀, hright₀, hcompatible₀, hd₀⟩ := hd γ hγ
  let _ := hμ₀
  let _ := hμ
  let _ := hη₀
  let _ := hright₀
  let _ := O.haar
  let _ := O.rightInvariant
  exact NormOneOrbitalInTemperedTraceClosure.of_compatible_measures
    D C (γ := γ) (η₀ := η₀) (η := O.centralizer) hcompatible₀ O.compatible (hd₀ χ hχ)

/-- Fixed-measure norm-one density suffices for regular orbital determination
at every Haar normalization and with the prescribed full central character. -/
def HarrisTemperedTraceRegularOrbitalFixedMeasureReductionStatement : Prop :=
  HarrisNormOneFixedMeasureTemperedOrbitalDensityStatement.{u,v,w,h} D C →
    HarrisTemperedTraceRegularOrbitalStatement.{u,v,w,h} D C

theorem harrisTemperedTraceRegularOrbitalFixedMeasureReduction :
    HarrisTemperedTraceRegularOrbitalFixedMeasureReductionStatement.{u,v,w,h} D C :=
  fun h => harrisTemperedTraceRegularOrbitalReduction D C
    (harrisNormOneTemperedOrbitalDensity_of_fixedMeasures D C h)

end Langlands.Shimura.KottwitzReal
