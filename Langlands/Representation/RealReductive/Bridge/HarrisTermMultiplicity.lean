import Langlands.Representation.RealReductive.Bridge.HarrisCompactVirtualZeroMultiplicity
import Langlands.Representation.RealReductive.Bridge.BasicDataCentralCharacter
import Langlands.Representation.RealReductive.InductionBasicStatement
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.Instances.HarrisSimilitudeConnectedRealPointsProof

/-! # Multiplicities of compact types in the terms of a Harris expansion -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal SimilitudeAmbient Langlands.Archimedean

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
local notation "R" => harrisSimilitude D C
local notation "K" => RealReductiveGroup.maximalCompact R

/-- For a finite orthogonal decomposition of a Hilbert representation `π` of `G` by isometric
intertwining embeddings of Harris representations `Q k` with one central character, the
multiplicity of every continuous compact type `τ` in the Harish-Chandra space of `π` is the sum
of its multiplicities in those of the `Q k`. -/
theorem finrank_gkIntertwiners_of_harrisOrthogonalEmbeddings {ι : Type*} [Fintype ι]
    (Q : ι → RealRepresentation.{u,v,w,h} D C) {χ : Subgroup.center G →* ℂˣ}
    (hQ : ∀ k, KottwitzReal.HasCentralCharacter σ (Q k).linearAction χ)
    {π : HilbertRepresentation.{w, h'} G} (e : ∀ k, (Q k).Space →ₗᵢ[ℂ] π.Space)
    (he : ∀ k (g : G) x, e k ((Q k).action g x) = π.action g (e k x))
    (horth : ∀ k k', k ≠ k' → ∀ x y, inner ℂ (e k x) (e k' y) = 0)
    (hspan : (⨆ k, LinearMap.range (e k).toLinearMap) = ⊤) (d : ℕ)
    (τ : letI : Module.Finite ℚ A := D.finite_rat
      K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ) :
    letI : Module.Finite ℚ A := D.finite_rat
    Module.finrank ℂ (gkIntertwiners (harishChandraKAction R π.toFrechet) d τ) =
      ∑ k, Module.finrank ℂ (gkIntertwiners
        (harishChandraKAction R (harrisHilbertRepresentation D C (Q k)).toFrechet) d τ) :=
  letI : Module.Finite ℚ A := D.finite_rat
  finrank_gkIntertwiners_orthogonalSum (τ' := fun k => harrisHilbertRepresentation D C (Q k))
    e he horth hspan
    (fun k => RealRepresentation.isAdmissibleLC_of_hasCentralCharacter D C (Q k) (hQ k)) d τ hτ

/-- Given the basic properties of normalized induction, the multiplicities of compact types in
the Harish-Chandra space of a basic representation `π_{δ,ν}` of the Harris similitude group do
not depend on `ν`: in the compact picture the spaces and the actions of `K` are the same. -/
theorem ParabolicPair.finrank_gkIntertwiners_normalizedInduction_eq
    (hS52 : InductionBasicStatement.{w, w, h}) :
    letI : Module.Finite ℚ A := D.finite_rat
    ∀ (P : ParabolicPair R) (δ : HilbertRepresentation.{w, h} P.zeroLeviSubgroup)
      {ν₁ : P.ComplexDual}, P.IsBasicData δ ν₁ → ∀ (ν ν' : P.ComplexDual) (d : ℕ)
      (τ : K →* Matrix (Fin d) (Fin d) ℂ),
      Module.finrank ℂ (gkIntertwiners
          (harishChandraKAction R (P.normalizedInduction δ ν).toFrechet) d τ) =
        Module.finrank ℂ (gkIntertwiners
          (harishChandraKAction R (P.normalizedInduction δ ν').toFrechet) d τ) := by
  let : Module.Finite ℚ A := D.finite_rat
  intro P δ ν₁ hδ ν ν' d τ
  have hR : (R).IsInnerType :=
    connectedRealPointsInnerType _ _ _ (harrisSimilitudeConnectedRealPoints D C)
  obtain ⟨Cb, hCb⟩ := (hS52 _ _ R P hR).2.2 δ hδ.isUnitary hδ.isIrreducible
  exact finrank_gkIntertwiners_eq_of_compact
    (P.normalizedInductionParameterEquiv δ ν ν').toLinearEquiv
    (P.normalizedInductionParameterEquiv_action_compact δ ν ν')
    ((HilbertRepresentation.isAdmissibleLC_iff _ K).mpr (hCb ν).1)
    ((HilbertRepresentation.isAdmissibleLC_iff _ K).mpr (hCb ν').1) d τ

/-- Given the multiplicity statement in the universe of the general expansion, the
multiplicities of compact types of a Harris representation `P` follow the expansion
`[X] = ∑ j, a j • [Y j]` of the module `X` of an isometric model `π` of `P` into the modules
`Y j` of Hilbert representations `π_j`. -/
theorem RealRepresentation.finrank_gkIntertwiners_eq_sum_of_expansion
    (hS : letI : Module.Finite ℚ A := D.finite_rat
      KTypeMultiplicityStatement.{w, w, max w h} R)
    (P : RealRepresentation.{u,v,w,h} D C) {χ : Subgroup.center G →* ℂˣ}
    (hχ : KottwitzReal.HasCentralCharacter σ P.linearAction χ)
    {π : HilbertRepresentation.{w, max w h} G} (e : P.Space ≃ₗᵢ[ℂ] π.Space)
    (he : ∀ (g : G) (x : P.Space), e (P.action g x) = π.action g (e x))
    (hadm : letI : Module.Finite ℚ A := D.finite_rat
      IsAdmissibleLC π.action K)
    {m : ℕ} (a : Fin m → ℤ) (πj : Fin m → HilbertRepresentation.{w, max w h} G)
    (X : letI : Module.Finite ℚ A := D.finite_rat
      FiniteLengthHarishChandraModule.{w, w, max w h} R)
    (Y : letI : Module.Finite ℚ A := D.finite_rat
      Fin m → FiniteLengthHarishChandraModule.{w, w, max w h} R)
    (hX : letI : Module.Finite ℚ A := D.finite_rat
      X.val.IsOfHilbertRepresentation π)
    (hY : letI : Module.Finite ℚ A := D.finite_rat
      ∀ j, (Y j).val.IsOfHilbertRepresentation (πj j))
    (hXY : letI : Module.Finite ℚ A := D.finite_rat
      grothendieckGroup.ofObject R X = ∑ j, a j • grothendieckGroup.ofObject R (Y j))
    (d : ℕ) (τ : letI : Module.Finite ℚ A := D.finite_rat
      K →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ)
    (hirr : Representation.IsIrreducible (Matrix.toLinAlgEquiv'.toRingEquiv.toMonoidHom.comp τ)) :
    letI : Module.Finite ℚ A := D.finite_rat
    (Module.finrank ℂ (gkIntertwiners
        (harishChandraKAction R (harrisHilbertRepresentation D C P).toFrechet) d τ) : ℤ) =
      ∑ j, a j * (Module.finrank ℂ (gkIntertwiners
        (harishChandraKAction R (πj j).toFrechet) d τ) : ℤ) := by
  let : Module.Finite ℚ A := D.finite_rat
  rw [finrank_gkIntertwiners_eq_of_compact (π₁ := harrisHilbertRepresentation D C P) (π₂ := π)
      e.toLinearEquiv (fun k x => he k x)
      (RealRepresentation.isAdmissibleLC_of_hasCentralCharacter D C P hχ) hadm d τ,
    ← finrank_gkIntertwiners_of_isOfHilbertRepresentation X.val hX d τ,
    finrank_gkIntertwiners_eq_sum_of_grothendieck hS a X Y hXY d τ hτ hirr]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finrank_gkIntertwiners_of_isOfHilbertRepresentation (Y j).val (hY j) d τ]

end Langlands.RealReductive.Bridge
