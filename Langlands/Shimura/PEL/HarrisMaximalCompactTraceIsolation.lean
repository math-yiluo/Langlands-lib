import Langlands.Shimura.PEL.HarrisFullGroupMaximalCompact
import Langlands.Shimura.PEL.HarrisSplitCentreTraceTransfer

/-! # Harris trace isolation from full-group realization at a maximal compact -/

noncomputable section

open NumberField Algebra MeasureTheory MeasureTheory.Measure
open Langlands.Analysis.OperatorIdeals Langlands.FiniteVectors
open scoped Langlands.Shimura.KottwitzReal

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

/-- Realization of a fixed-character profile with left translations by the specified compact. -/
def HarrisMaximalCompactTraceRealizationStatement (K : Subgroup G)
    {χ : Subgroup.center G →* ℂˣ} {μ : Measure G₁} (α : Measure ↥positiveRealScalars)
    (families : Set (BasicTraceFamily.{u,v,w,h} D C χ μ)) : Prop :=
  ∀ profile : RealRepresentation.{u,v,w,h} D C → ℂ,
    (∀ P Q, P.IsEquivalent Q → profile P = profile Q) →
    (∃ (m : ℕ) (support : Fin m → RealRepresentation.{u,v,w,h} D C),
      ∀ P, HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ →
        profile P ≠ 0 → ∃ j, P.IsEquivalent (support j)) →
    (∀ B ∈ families, ∀ t : Fin B.dim → ℝ, ∑ k, profile (B.constituent t k) = 0) →
    ∃ f : G → ℂ, AlgebraInvolution.IsSmoothReal σ f ∧ HasCompactSupport f ∧
      IsFiniteVector (Langlands.FunctionAction.functionRepresentation K G) f ∧
      ∀ P : RealRepresentation.{u,v,w,h} D C,
        HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ →
        ∃ T : P.Space →L[ℂ] P.Space, IsTraceClass T ∧ operatorTrace T = profile P ∧
          ∀ x : P.Space, T x = ∫ g : G, f g • P.action g x ∂(splitCentreProductMeasure σ α μ)

/-- Trace realization at a maximal compact and disjointness use the same proper families. -/
def HarrisMaximalCompactTraceIsolationSpectralInputs : Prop :=
  ∀ (K : Subgroup G), Langlands.CompactIwasawa.IsMaximalCompact K →
    ∀ (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁), IsHaarMeasure μ →
      ∃ (α : Measure ↥positiveRealScalars)
        (families : Set (BasicTraceFamily.{u,v,w,h} D C χ μ)), IsHaarMeasure α ∧
          HarrisMaximalCompactTraceRealizationStatement D C K α families ∧
          HarrisProperInductionDisjointnessStatement D C families

/-- Full-group trace realization at a maximal compact and proper-induction disjointness
imply Harris trace isolation. -/
def HarrisMaximalCompactTraceIsolationReductionStatement : Prop :=
  HarrisMaximalCompactTraceIsolationSpectralInputs.{u,v,w,h} D C →
    HarrisDiscreteSeriesTraceIsolationStatement.{u,v,w,h} D C

theorem harrisMaximalCompactTraceIsolationReduction :
    HarrisMaximalCompactTraceIsolationReductionStatement.{u,v,w,h} D C := by
  intro hspectral
  obtain ⟨K, hmax, hker, _⟩ := harrisFullGroupMaximalCompact D C
  have hK : harrisCompactFactor D C ≤ K := by
    rw [← hker]
    exact inf_le_left
  refine harrisFullGroupTraceIsolationReduction D C ?_
  intro χ μ hμ
  obtain ⟨α, families, hα, hrealize, hdisjoint⟩ := hspectral K hmax χ μ hμ
  refine ⟨α, families, hα, ?_, hdisjoint⟩
  intro profile hprofile hsupport hsum
  obtain ⟨f, hsmooth, hcompact, hfinite, htrace⟩ := hrealize profile hprofile hsupport hsum
  exact ⟨f, hsmooth, hcompact, isFiniteVector_harrisCompactFactor_of_le D C hK hfinite, htrace⟩

end Langlands.Shimura.KottwitzReal
