import Langlands.Representation.RealReductive.Bridge.IsometricTransport
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeHilbertRealization
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeTempered
import Langlands.Representation.RealReductive.Bridge.HarrisSimilitudeRepresentationBridgeProof

/-! # Harris representations realizing Hilbert actions of the similitude group, with traces,
temperedness and central characters -/

noncomputable section

open MeasureTheory
open Langlands.Archimedean (linearRepresentation)
open Langlands.Shimura Langlands.Shimura.KottwitzReal

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

universe u v w h h'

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
local notation "G₁" => normOne σ
local notation "R" => harrisSimilitude D C
local notation "K" => RealReductiveGroup.maximalCompact R

/-- The trace of a Harris representation is the trace on the norm-one subgroup. -/
theorem RealRepresentation.hasTrace_iff_hasTraceOn (P : RealRepresentation.{u,v,w,h} D C)
    (μ : Measure G₁) (f : G → ℂ) (c : ℂ) :
    P.HasTrace μ f c ↔ HasTraceOn P.action G₁ μ f c :=
  Iff.rfl

/-- An irreducible admissible Hilbert action of the Harris similitude group on a separable
space is realized by a Harris representation in any universe, through an intertwining
isometric equivalence. The realization has the same traces (with the norm-one Haar measure
carried to the zero group), the same temperedness and the same central characters, and the
positive scalars act on it by a character. -/
theorem exists_realRepresentation_transfer (π : HilbertRepresentation.{w,h'} G)
    (hsep : TopologicalSpace.SeparableSpace π.Space) (hirr : π.IsIrreducible)
    (hadm : letI : Module.Finite ℚ A := D.finite_rat; Archimedean.IsAdmissible π.action K) :
    letI : Module.Finite ℚ A := D.finite_rat
    ∃ (P : RealRepresentation.{u,v,w,h} D C) (e : π.Space ≃ₗᵢ[ℂ] P.Space),
      (∀ (g : G) (x : π.Space), e (π.action g x) = P.action g (e x)) ∧
      (∀ (μ : Measure G₁) (f : G → ℂ) (c : ℂ), P.HasTrace μ f c ↔
        HasTraceOn π.action (R).zeroGroup
          (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ) f c) ∧
      (∀ μ : Measure G₁, P.IsTempered μ ↔ IsTempered R π
          (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ)) ∧
      (∀ ω : Subgroup.center G →* ℂˣ, KottwitzReal.HasCentralCharacter σ P.linearAction ω ↔
        RealReductive.HasCentralCharacter R (linearRepresentation π.action) ω) ∧
      ∃ ψ : positiveRealScalars →* ℂˣ, ∀ (r : positiveRealScalars) (x : P.Space),
        P.action (scalarPoint σ r.val) x = (ψ r : ℂ) • x := by
  let : Module.Finite ℚ A := D.finite_rat
  obtain ⟨P, e, he⟩ := exists_harrisRepresentation_of_separableHilbert.{u,v,w,h,h'} D C π hsep
    hirr hadm
  have he' := symm_intertwining_of_linearIsometryEquiv e he
  obtain ⟨ψ, hψ⟩ := exists_positiveScalarCharacter_of_cartanAdmissible D C π hirr hadm
  have hψP : ∀ (r : positiveRealScalars) (x : P.Space),
      P.action (scalarPoint σ r.val) x = (ψ r : ℂ) • x := by
    intro r x
    rw [← e.apply_symm_apply x, ← he, hψ, map_smul]
  refine ⟨P, e, he, fun μ f c => ?_, fun μ => ?_, fun ω => ?_, ψ, hψP⟩
  · rw [RealRepresentation.hasTrace_iff_hasTraceOn,
      ← hasTraceOn_map_normOneZeroGroupEquiv_iff σ (D.realPositiveKottwitzHom C)]
    exact (hasTraceOn_iff_of_linearIsometryEquiv e he _ _ _).symm
  · rw [← isTempered_map_normOneZeroGroupEquiv_iff D C P μ hψP]
    exact ⟨fun h => IsTempered.of_linearIsometryEquiv (π := harrisHilbertRepresentation D C P)
        e.symm he' h, fun h => IsTempered.of_linearIsometryEquiv e he h⟩
  · exact ⟨hasCentralCharacter_of_linearIsometryEquiv R e.symm he' ω,
      hasCentralCharacter_of_linearIsometryEquiv R e he ω⟩

/-- The character of the split component of the similitude group obtained by restricting a
character of the centre (`harrisSimilitude_splitComponent_le_center`). -/
def splitCharacterOfCenter (χ : Subgroup.center G →* ℂˣ) :
    letI : Module.Finite ℚ A := D.finite_rat
    (R).splitComponent →* ℂˣ :=
  letI : Module.Finite ℚ A := D.finite_rat
  χ.comp (Subgroup.inclusion (harrisSimilitude_splitComponent_le_center D C))

/-- The input of the general expansion for a Harris representation `P` with central character
`χ⁻¹`: a character of the positive scalars on `P`, and an isometric model of `P` in the universe
`max w h` that is irreducible, admissible for the maximal compact subgroup and has the central
character `χ⁻¹`, whose restriction to the split component is the inverse of the restriction of
`χ`. -/
theorem RealRepresentation.exists_expansionInput (P : RealRepresentation.{u,v,w,h} D C)
    (χ : Subgroup.center G →* ℂˣ) (hχ : KottwitzReal.HasCentralCharacter σ P.linearAction χ⁻¹) :
    letI : Module.Finite ℚ A := D.finite_rat
    (∃ ψ : positiveRealScalars →* ℂˣ, ∀ (r : positiveRealScalars) (x : P.Space),
      P.action (scalarPoint σ r.val) x = (ψ r : ℂ) • x) ∧
    ∃ (π : HilbertRepresentation.{w, max w h} G) (e : P.Space ≃ₗᵢ[ℂ] π.Space),
      (∀ (g : G) (x : P.Space), e (P.action g x) = π.action g (e x)) ∧ π.IsIrreducible ∧
      IsAdmissibleLC π.action K ∧
      RealReductive.HasCentralCharacter R (linearRepresentation π.action) χ⁻¹ ∧
      ∀ (z : Subgroup.center G) (hz : z.val ∈ (R).splitComponent),
        χ⁻¹ z = (splitCharacterOfCenter D C χ ⟨z.val, hz⟩)⁻¹ := by
  let : Module.Finite ℚ A := D.finite_rat
  let πP := harrisHilbertRepresentation D C P
  have hirr : πP.IsIrreducible := P.irreducible
  have hsplit : ∃ chi : (R).splitComponent →* ℂˣ,
      ∀ (a : (R).splitComponent) (x : πP.Space), πP.action a x = (chi a : ℂ) • x :=
    ⟨(splitCharacterOfCenter D C χ)⁻¹, fun a x =>
      hχ ⟨a.val, harrisSimilitude_splitComponent_le_center D C a.2⟩ x⟩
  have hadmK : Archimedean.IsAdmissible πP.action K :=
    (harrisSimilitudeRepresentationBridge.{u,v,w,h,h} D C).1 πP hsplit P.admissible
  have hψ := exists_positiveScalarCharacter_of_cartanAdmissible D C πP hirr hadmK
  have : TopologicalSpace.SeparableSpace πP.Space := by
    have := RealReductiveGroup.secondCountableTopology R
    exact separableSpace_of_isTopologicallyIrreducible πP.continuous_action hirr
  obtain ⟨π, e, he⟩ := HilbertRepresentation.exists_lift.{w, h, max w h} πP
  exact ⟨hψ, π, e, he, IsTopologicallyIrreducible.of_linearIsometryEquiv e he hirr,
    (HilbertRepresentation.isAdmissibleLC_iff π K).mpr
      (isAdmissible_of_linearIsometry e.symm.toLinearIsometry
        (symm_intertwining_of_linearIsometryEquiv e he) hadmK),
    hasCentralCharacter_of_linearIsometryEquiv R e he χ⁻¹ hχ, fun _ _ => rfl⟩

end Langlands.RealReductive.Bridge
