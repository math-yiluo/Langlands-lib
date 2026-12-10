import Langlands.Representation.RealReductive.Bridge.HarrisBasicTermExpansion
import Langlands.Representation.RealReductive.Bridge.HarrisTermMultiplicity
import Langlands.Representation.RealReductive.Bridge.HarrisInfinitesimalCharacterTransfer
import Langlands.Representation.RealReductive.Bridge.BasicLineInfinitesimalCharacter

/-! # One term of a basic trace expansion for the Harris similitude group

A basic representation `π_{δ,ν}` of the Harris similitude group with central character `χ⁻¹`
and infinitesimal character `ξ` contributes to a basic trace expansion either finitely many
tempered Harris representations or one one-dimensional basic trace family. This module records
everything the expansion needs from one such term: the infinitesimal characters of the tempered
pieces, a central element acting through a nonconstant polynomial on the constituents of the
family, the compact equivalence of the constituents of the family, the multiplicities of
compact types, and the trace (Clozel–Delorme 1990, §5.2 and Théorème 1). -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace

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
local notation "G₁" => normOne σ
local notation "R" => harrisSimilitude D C
local notation "K" => RealReductiveGroup.maximalCompact R
local notation "Z𝔤" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ D.complexLieAlgebra)

/-- The map from the centre of the enveloping algebra of the Harris Lie algebra to the centre of
the enveloping algebra of the complexified Lie algebra of the similitude group is surjective. -/
theorem harrisEnvelopingCenterMap_surjective :
    letI : Module.Finite ℚ A := D.finite_rat
    Function.Surjective (harrisEnvelopingCenterMap D C) := by
  let : Module.Finite ℚ A := D.finite_rat
  intro z
  refine ⟨⟨envelopingHom (harrisSimilitudeComplexLieEquiv D C).symm.toLieHom z.val,
    envelopingHom_mem_center (harrisSimilitudeComplexLieEquiv D C).symm z.2⟩, ?_⟩
  exact Subtype.ext (envelopingHom_symm_apply (harrisSimilitudeComplexLieEquiv D C) z.val)

/-- A Harris representation with a central character, embedded by an intertwining isometry into
a Hilbert representation whose Harish-Chandra space has infinitesimal character `ξ`, has a
nonzero finite part on which the centre of the enveloping algebra acts through `ξ`. -/
theorem RealRepresentation.lift_center_eq_of_hasInfinitesimalCharacterOnHarishChandraModule
    (P : RealRepresentation.{u,v,w,h} D C) {χ : Subgroup.center G →* ℂˣ}
    (hχ : KottwitzReal.HasCentralCharacter σ P.linearAction χ) :
    letI : Module.Finite ℚ A := D.finite_rat
    ∀ {π : HilbertRepresentation.{w, h'} G} {ξ : (R).envelopingCenter →ₐ[ℂ] ℂ},
      HasInfinitesimalCharacterOnHarishChandraModule R π.toFrechet ξ →
      ∀ ι : P.Space →ₗᵢ[ℂ] π.Space, (∀ g x, ι (P.action g x) = π.action g (ι x)) →
      Nontrivial P.finitePart.toSubmodule ∧
        ∀ z : Z𝔤, UniversalEnvelopingAlgebra.lift ℂ P.lie z =
          ξ (harrisEnvelopingCenterMap D C z) • 1 := by
  let : Module.Finite ℚ A := D.finite_rat
  intro π ξ hπ ι hι
  obtain ⟨hmem, ρ, dπ, hHC, hlie⟩ := (harrisSimilitudeRepresentationBridge.{u,v,w,h,h} D C).2.2 P
    ⟨positiveScalarCharacter σ χ, fun r x => hχ (scalarCentral σ r.val) x⟩
  obtain ⟨ρ₂, dπ₂, h₂, hξ⟩ := hπ
  have hdπ : HasSpecifiedInfinitesimalCharacter R dπ ξ :=
    HasSpecifiedInfinitesimalCharacter.of_linearIsometry R
      (π₁ := harrisHilbertRepresentation D C P) ι hι hHC h₂ hξ
  exact ⟨RealRepresentation.nontrivial_finitePart_of_harishChandraSpace D C P hmem,
    RealRepresentation.lift_center_eq_of_hasSpecifiedInfinitesimalCharacter D C P hmem hlie hdπ⟩

set_option maxHeartbeats 1000000 in
/-- **One term of a basic trace expansion.** Let `π_{δ,ν}` be a basic representation of the
Harris similitude group with central character `χ⁻¹` whose Harish-Chandra space has
infinitesimal character `ξ`. Given the basic properties of the general theory, there are
finitely many tempered Harris representations `Q k` with central character `χ⁻¹`, nonzero
finite part and infinitesimal character `ξ`, and finitely many basic trace families `B k` with
parameters `ν' k`, such that

* a central element acts on the constituents of each `B k` at `t` by the value at a coordinate
  of `t` of a nonconstant polynomial;
* the constituents of each `B k` at every `t` are compactly equivalent to those at `0`;
* the multiplicity of every continuous compact type in `π_{δ,ν}` is the sum of its
  multiplicities in the `Q k` and in the constituents of the `B k` at `0`;
* the trace of `π_{δ,ν}` is the sum of the traces of the `Q k` and of the values
  `(B k).trace f (ν' k)`. -/
theorem exists_unifiedTermExpansion (χ : Subgroup.center G →* ℂˣ) (μ : Measure G₁)
    [IsHaarMeasure μ]
    (hS83 : letI : Module.Finite ℚ A := D.finite_rat
      letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      BasicImaginaryTemperedStatement.{w, w, h} R)
    (hS52 : InductionBasicStatement.{w, w, h})
    (hS84 : letI : Module.Finite ℚ A := D.finite_rat
      BasicCentralCharacterStatement.{w, w, h} R)
    (hS91 : letI : Module.Finite ℚ A := D.finite_rat
      letI : MeasurableSpace (⊤ : Subgroup G) := borel _
      haveI : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
      InducedTraceHolomorphyStatement.{w, w, h} R)
    (hline : letI : Module.Finite ℚ A := D.finite_rat
      BasicLinePolynomialInfinitesimalCharacter.{w, w, h} R) :
    letI : Module.Finite ℚ A := D.finite_rat
    ∀ (P : ParabolicPair R) (δ : HilbertRepresentation.{w, h} P.zeroLeviSubgroup)
      (ν : P.ComplexDual), P.IsBasicData δ ν →
      RealReductive.HasCentralCharacter R
        (linearRepresentation (P.normalizedInduction δ ν).action) χ⁻¹ →
      ∀ ξ : (R).envelopingCenter →ₐ[ℂ] ℂ,
      HasInfinitesimalCharacterOnHarishChandraModule R (P.normalizedInduction δ ν).toFrechet ξ →
      ∃ (m : ℕ) (Q : Fin m → RealRepresentation.{u,v,w,h} D C) (l : ℕ)
        (B : Fin l → BasicTraceFamily.{u,v,w,h} D C χ μ) (ν' : ∀ k, Fin (B k).dim → ℂ),
        (∀ k, (Q k).IsTempered μ ∧ KottwitzReal.HasCentralCharacter σ (Q k).linearAction χ⁻¹ ∧
          Nontrivial (Q k).finitePart.toSubmodule ∧
          ∀ z : Z𝔤, UniversalEnvelopingAlgebra.lift ℂ (Q k).lie z =
            ξ (harrisEnvelopingCenterMap D C z) • 1) ∧
        (∀ k, ∃ (z : Z𝔤) (i : Fin (B k).dim) (p : Polynomial ℂ),
          Function.Injective (fun t : Fin (B k).dim → ℝ => (t i : ℂ)) ∧ 0 < p.natDegree ∧
          ∀ t (k' : Fin ((B k).length t)) (c : ℂ),
            UniversalEnvelopingAlgebra.lift ℂ ((B k).constituent t k').lie z = c • 1 →
              p.eval (t i : ℂ) = c) ∧
        (∀ k t, HarrisCompactFamilyEquivalent D C ((B k).constituent t) ((B k).constituent 0)) ∧
        (∀ (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ), Continuous τ →
          Module.finrank ℂ (gkIntertwiners
              (harishChandraKAction R (P.normalizedInduction δ ν).toFrechet) d τ) =
            ∑ k, Module.finrank ℂ (gkIntertwiners
              (harishChandraKAction R (harrisHilbertRepresentation D C (Q k)).toFrechet) d τ) +
            ∑ x : Σ k, Fin ((B k).length 0), Module.finrank ℂ (gkIntertwiners
              (harishChandraKAction R
                (harrisHilbertRepresentation D C ((B x.1).constituent 0 x.2)).toFrechet) d τ)) ∧
        ∀ (f : KottwitzReal.TestFunction σ χ) (c : Fin m → ℂ),
          (∀ k, (Q k).HasTrace μ f.toFun (c k)) →
          HasTraceOn (P.normalizedInduction δ ν).action (R).zeroGroup
            (Measure.map (normOneZeroGroupEquiv σ (D.realPositiveKottwitzHom C)) μ)
            f.toFun (∑ k, c k + ∑ k, (B k).trace f (ν' k)) := by
  let : Module.Finite ℚ A := D.finite_rat
  intro P δ ν hδ hcent ξ hξ
  rcases exists_basicTermExpansion.{u,v,w,h} D C χ μ hS83 hS52 hS84 hS91 P δ ν hδ hcent with
    ⟨m, Q, e, hQt, hQc, -, he, horth, hspan, htr⟩ |
    ⟨B, ν₀, α, s, hdim, hν, hα0, -, hBtr, hBcon, hBcpt⟩
  · refine ⟨m, Q, 0, fun k => k.elim0, fun k => k.elim0,
      fun k => ⟨hQt k, hQc k,
        RealRepresentation.lift_center_eq_of_hasInfinitesimalCharacterOnHarishChandraModule D C
          (Q k) (hQc k) hξ (e k) (he k)⟩,
      fun k => k.elim0, fun k => k.elim0, fun d τ hτ => ?_, fun f c hc => ?_⟩
    · rw [finrank_gkIntertwiners_of_harrisOrthogonalEmbeddings D C Q hQc e he horth hspan d τ hτ]
      simp
    · convert htr f c hc using 1
      simp
  have hδ₀ : P.IsBasicData δ ν₀ := hδ
  subst hν
  have hsub : Subsingleton (Fin B.dim) := by
    rw [hdim]
    infer_instance
  let i₀ : Fin B.dim := ⟨0, by omega⟩
  refine ⟨0, fun k => k.elim0, 1, fun _ => B, fun _ => s, fun k => k.elim0, fun _ => ?_,
    fun _ t => hBcpt t, fun d τ hτ => ?_, fun f c _ => ?_⟩
  · have h1 := hline P
    have h2 := h1 δ
    have h3 := h2 ν₀ α hδ₀
    have h4 := h3 hα0
    obtain ⟨z₀, p, hp, hps⟩ := h4
    have hsurj := harrisEnvelopingCenterMap_surjective D C
    obtain ⟨z, hz⟩ := hsurj z₀
    refine ⟨z, i₀, p.comp (Polynomial.C Complex.I * Polynomial.X), ?_, ?_, ?_⟩
    · intro t t' htt
      funext j
      rw [Subsingleton.elim j i₀]
      exact Complex.ofReal_injective htt
    · rw [Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ Complex.I_ne_zero, mul_one]
      exact hp
    · intro t k c hc
      obtain ⟨ξs, hξs, hξsz⟩ := hps (((∑ i, t i : ℝ) : ℂ) * Complex.I)
      obtain ⟨e', he', -, -⟩ := hBcon t
      obtain ⟨hnt, hlift⟩ :=
        RealRepresentation.lift_center_eq_of_hasInfinitesimalCharacterOnHarishChandraModule D C
          (B.constituent t k) (B.hasCentralCharacter_constituent t k) hξs (e' k) (he' k)
      have := hnt
      rw [hlift z, smul_one_eq_smul_one_iff] at hc
      rw [← hc, hz, hξsz, Polynomial.eval_comp, Fintype.sum_subsingleton t i₀,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_comm]
  · rw [ParabolicPair.finrank_gkIntertwiners_normalizedInduction_eq D C hS52 P δ hδ _
      (ν₀ + (((∑ i, (0 : Fin B.dim → ℝ) i : ℝ) : ℂ) * Complex.I) • α) d τ]
    obtain ⟨e₀, he₀, horth₀, hspan₀⟩ := hBcon 0
    rw [finrank_gkIntertwiners_of_harrisOrthogonalEmbeddings D C (B.constituent 0)
      (B.hasCentralCharacter_constituent 0) e₀ he₀ horth₀ hspan₀ d τ hτ]
    simp [Fintype.sum_sigma]
  · convert hBtr f s using 1
    simp

end Langlands.RealReductive.Bridge
