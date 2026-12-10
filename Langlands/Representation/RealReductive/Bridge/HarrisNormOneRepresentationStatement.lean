import Langlands.Representation.RealReductive.Bridge.HarrisNormOneScopeStatement
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeTempered
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup
import Langlands.Representation.RealReductive.ZeroGroupRestriction

/-! # Real representations on the Harris norm-one realization -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField MeasureTheory Langlands.Shimura Langlands.Shimura.KottwitzReal

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "R" => harrisSimilitude D C
local notation "S" => harrisNormOneRealReductive D C

variable [Module.Finite ℚ A]

/-- The norm-one slice and the zero group of its real reductive realization, with
the identity map on ambient similitude points. -/
def harrisNormOneSectionEquiv : G₁ ≃ₜ* (S).zeroGroup := by
  let e := normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)
  let e₀ : (R).zeroGroup ≃* (S).zeroGroup :=
    Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr
      ((R).zeroGroup_zeroReductive (isInnerType_harrisSimilitude D C)).symm)
  exact {
    toMulEquiv := e.toMulEquiv.trans e₀
    continuous_toFun := e.continuous.subtype_mk _
    continuous_invFun := e.symm.continuous.comp continuous_subtype_val }

/-- The Hilbert action restricted to the norm-one realization. -/
def harrisNormOneHilbertRepresentation (P : RealRepresentation.{u,v,w,h} D C) :
    HilbertRepresentation.{w,h} (R).zeroGroup :=
  (harrisHilbertRepresentation D C P).restrict (R).zeroGroup

/-- Pushforward of the given norm-one measure to the zero group used for
integration in the restricted realization. -/
def harrisNormOneMeasure [MeasurableSpace (S).zeroGroup] (μ : Measure G₁) :
    Measure (S).zeroGroup :=
  Measure.map (harrisNormOneSectionEquiv D C) μ

omit [Module.Finite ℚ A] in
/-- With a prescribed central character, the restricted Hilbert representation
is admissible of finite length and has the original finite vectors. Haar measure
and traces are transported through the identification of the integration domains. -/
def HarrisNormOneRepresentationStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  (∀ [MeasurableSpace (S).zeroGroup] [BorelSpace (S).zeroGroup],
    ∀ (μ : Measure G₁), μ.IsHaarMeasure → (harrisNormOneMeasure D C μ).IsHaarMeasure) ∧
  ∀ P : RealRepresentation.{u,v,w,h} D C,
    let V := harrisNormOneHilbertRepresentation D C P
    (∀ [MeasurableSpace (S).zeroGroup] [BorelSpace (S).zeroGroup],
      ∀ (μ : Measure G₁) (f : (R).zeroGroup → ℂ) (F : G → ℂ) (c : ℂ),
        (∀ g : G₁, f (harrisNormOneSectionEquiv D C g) = F g) →
        (HasTraceOn V.action (S).zeroGroup (harrisNormOneMeasure D C μ) f c ↔
          P.HasTrace μ F c)) ∧
    ∀ (χ : Subgroup.center G →* ℂˣ), KottwitzReal.HasCentralCharacter σ P.linearAction χ →
      IsAdmissibleLC V.action (S).maximalCompact ∧
      (∀ x : P.Space, x ∈ harishChandraSpace S V.toFrechet ↔ x ∈ P.finitePart.toSubmodule) ∧
      ∃ (ρ : Representation ℂ (S).maximalCompact (harishChandraSpace S V.toFrechet))
        (dπ : (S).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace S V.toFrechet))
        (hHC : IsHarishChandraModuleOf S V.toFrechet ρ dπ),
        (GKModule.ofRepresentation V.toFrechet ρ dπ hHC).HasFiniteLength

end Langlands.RealReductive.Bridge
