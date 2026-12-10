import Langlands.Representation.RealReductive.Bridge.HarrisInfinitesimalCharacterTransfer
import Langlands.Representation.RealReductive.Bridge.HarrisRealizationTransfer
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Representation.RealReductive.CharacterExpansionTraceStatement
import Langlands.Representation.RealReductive.Instances.HarrisSimilitudeConnectedRealPointsProof

/-! # Tempered terms of the expansion of a Harris representation

Realizations of tempered constituents as Harris representations, with temperedness for every
Haar measure on the norm-one group, and the comparison of the scalar actions of the enveloping
centre through a common infinitesimal character.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open Langlands.Archimedean (linearRepresentation)
open Langlands.Shimura Langlands.Shimura.KottwitzReal

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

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
local notation "Z𝔤" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra)

/-- Temperedness of a Harris representation does not depend on the Haar measure of the
norm-one group: two Haar measures differ by a positive scalar, which preserves `L^p`. -/
theorem RealRepresentation.isTempered_of_isHaarMeasure (P : RealRepresentation.{u,v,w,h} D C)
    {μ₀ μ : Measure G₁} [IsHaarMeasure μ₀] [IsHaarMeasure μ] (h : P.IsTempered μ₀) :
    P.IsTempered μ := by
  let : Module.Finite ℚ A := D.finite_rat
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : T2Space G₁ := t2Space_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  rw [isMulLeftInvariant_eq_smul μ μ₀]
  exact ⟨h.1, fun p hp x y => (h.2 p hp x y).smul_measure_nnreal⟩

/-- An irreducible admissible Hilbert representation of the similitude group on a separable
space, tempered for one Haar measure of the zero group and with central character `ω`, is
realized by a Harris representation `Q` in any universe. The realization has the traces of the
representation (with the norm-one Haar measure carried to the zero group), is tempered for
every Haar measure of the norm-one group, has central character `ω`, and the positive scalars
act on it by a character. -/
theorem exists_realRepresentation_of_tempered (π : HilbertRepresentation.{w,h'} G)
    (hsep : TopologicalSpace.SeparableSpace π.Space) (hirr : π.IsIrreducible)
    (hadm : letI : Module.Finite ℚ A := D.finite_rat; Archimedean.IsAdmissible π.action K)
    (htemp : letI : Module.Finite ℚ A := D.finite_rat
      ∃ μ : Measure (R).zeroGroup, μ.IsHaarMeasure ∧ IsTempered R π μ)
    {ω : Subgroup.center G →* ℂˣ}
    (hω : letI : Module.Finite ℚ A := D.finite_rat
      RealReductive.HasCentralCharacter R (linearRepresentation π.action) ω) :
    letI : Module.Finite ℚ A := D.finite_rat
    ∃ (Q : RealRepresentation.{u,v,w,h} D C) (e : π.Space ≃ₗᵢ[ℂ] Q.Space),
      (∀ (g : G) (x : π.Space), e (π.action g x) = Q.action g (e x)) ∧
      (∀ (μ : Measure G₁) (f : G → ℂ) (c : ℂ), Q.HasTrace μ f c ↔
        HasTraceOn π.action (R).zeroGroup
          (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ) f c) ∧
      (∀ (μ : Measure G₁), μ.IsHaarMeasure → Q.IsTempered μ) ∧
      KottwitzReal.HasCentralCharacter σ Q.linearAction ω ∧
      ∃ ψ : positiveRealScalars →* ℂˣ, ∀ (r : positiveRealScalars) (x : Q.Space),
        Q.action (scalarPoint σ r.val) x = (ψ r : ℂ) • x := by
  let : Module.Finite ℚ A := D.finite_rat
  obtain ⟨Q, e, he, htrace, htemp', hcent, hψ⟩ :=
    exists_realRepresentation_transfer.{u,v,w,h,h'} D C π hsep hirr hadm
  refine ⟨Q, e, he, htrace, fun μ hμ => ?_, (hcent ω).mpr hω, hψ⟩
  obtain ⟨μ₀, hμ₀, hμ₀temp⟩ := htemp
  have := hμ₀
  let φ : G₁ ≃ₜ* (R).zeroGroup := normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)
  let μ₁ : Measure G₁ := Measure.map φ.symm μ₀
  have : μ₁.IsHaarMeasure := φ.symm.isHaarMeasure_map μ₀
  have hmap : Measure.map φ μ₁ = μ₀ :=
    MeasurableEquiv.map_map_symm φ.toHomeomorph.toMeasurableEquiv
  have h₂ : IsTempered R π (Measure.map φ μ₁) := by rw [hmap]; exact hμ₀temp
  have h₁ : Q.IsTempered μ₁ := (htemp' μ₁).mpr h₂
  exact RealRepresentation.isTempered_of_isHaarMeasure D C Q h₁

/-- An irreducible Hilbert representation of the similitude group on a separable space,
admissible for the maximal compact subgroup, tempered for one Haar measure of the zero group and
with central character `ω`, embedded by an intertwining isometry in a Hilbert representation
that realizes a Harish-Chandra module with infinitesimal character `ξ`, is realized by a Harris
representation `Q` in any universe. The realization has the traces of the representation (with
the norm-one Haar measure carried to the zero group), is tempered for every Haar measure of the
norm-one group, has central character `ω` and a nonzero finite part, and the Harris enveloping
centre acts on its finite part through `ξ` and `harrisEnvelopingCenterMap`. -/
theorem exists_realRepresentation_of_isometricConstituent (π : HilbertRepresentation.{w,h'} G)
    (hsep : TopologicalSpace.SeparableSpace π.Space) (hirr : π.IsIrreducible)
    (hadm : letI : Module.Finite ℚ A := D.finite_rat; IsAdmissibleLC π.action K)
    (htemp : letI : Module.Finite ℚ A := D.finite_rat
      ∃ μ : Measure (R).zeroGroup, μ.IsHaarMeasure ∧ IsTempered R π μ)
    {ω : Subgroup.center G →* ℂˣ}
    (hω : letI : Module.Finite ℚ A := D.finite_rat
      RealReductive.HasCentralCharacter R (linearRepresentation π.action) ω) :
    letI : Module.Finite ℚ A := D.finite_rat
    ∀ {X : GKModule R} {π' : HilbertRepresentation G}, X.IsOfHilbertRepresentation π' →
    ∀ {ξ : (R).envelopingCenter →ₐ[ℂ] ℂ}, X.HasInfinitesimalCharacter ξ →
    ∀ ι : π.Space →ₗᵢ[ℂ] π'.Space, (∀ g x, ι (π.action g x) = π'.action g (ι x)) →
    ∃ (Q : RealRepresentation.{u,v,w,h} D C) (e : π.Space ≃ₗᵢ[ℂ] Q.Space),
      (∀ (g : G) (x : π.Space), e (π.action g x) = Q.action g (e x)) ∧
      (∀ (μ : Measure G₁) (f : G → ℂ) (c : ℂ), Q.HasTrace μ f c ↔
        HasTraceOn π.action (R).zeroGroup
          (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ) f c) ∧
      (∀ (μ : Measure G₁), μ.IsHaarMeasure → Q.IsTempered μ) ∧
      KottwitzReal.HasCentralCharacter σ Q.linearAction ω ∧
      Nontrivial Q.finitePart.toSubmodule ∧
      ∀ z : Z𝔤, UniversalEnvelopingAlgebra.lift ℂ Q.lie z =
        ξ (harrisEnvelopingCenterMap D C z) • 1 := by
  let : Module.Finite ℚ A := D.finite_rat
  intro X π' hX ξ hξ ι hι
  obtain ⟨Q, e, he, htrace, htemp', hcent, hψ⟩ :=
    exists_realRepresentation_of_tempered.{u,v,w,h,h'} D C π hsep hirr
      ((HilbertRepresentation.isAdmissibleLC_iff π K).mp hadm) htemp hω
  have he' := symm_intertwining_of_linearIsometryEquiv e he
  have hιQ : ∀ (g : G) (x : Q.Space),
      (ι.comp e.symm.toLinearIsometry) (Q.action g x) =
        π'.action g ((ι.comp e.symm.toLinearIsometry) x) := by
    intro g x
    change ι (e.symm (Q.action g x)) = π'.action g (ι (e.symm x))
    rw [he', hι]
  obtain ⟨hnt, hscalar⟩ := RealRepresentation.lift_center_eq_of_isOfHilbertRepresentation D C Q
    hψ hX hξ (ι.comp e.symm.toLinearIsometry) hιQ
  exact ⟨Q, e, he, htrace, htemp', hcent, hnt, hscalar⟩

/-- Two Harris representations with nonzero finite parts, on which the Harris enveloping centre
acts through the same scalars, satisfy the same scalar conditions for every central element. -/
theorem RealRepresentation.lift_eq_smul_one_iff_of_center_eq
    (P Q : RealRepresentation.{u,v,w,h} D C) (ζ : Z𝔤 → ℂ)
    (hP : Nontrivial P.finitePart.toSubmodule ∧
      ∀ z : Z𝔤, UniversalEnvelopingAlgebra.lift ℂ P.lie z = ζ z • 1)
    (hQ : Nontrivial Q.finitePart.toSubmodule ∧
      ∀ z : Z𝔤, UniversalEnvelopingAlgebra.lift ℂ Q.lie z = ζ z • 1) (z : Z𝔤) (c : ℂ) :
    UniversalEnvelopingAlgebra.lift ℂ Q.lie z = c • 1 ↔
      UniversalEnvelopingAlgebra.lift ℂ P.lie z = c • 1 :=
  haveI := hP.1
  haveI := hQ.1
  RealRepresentation.lift_eq_smul_one_iff_of_eq D C P Q z (ζ z) (hP.2 z) (hQ.2 z) c

end Langlands.RealReductive.Bridge
