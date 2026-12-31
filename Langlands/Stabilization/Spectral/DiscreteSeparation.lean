import Langlands.Stabilization.Spectral.CanonicalSeparation
import Langlands.Stabilization.Spectral.ArthurComponent

/-! # Discrete separation and absolute convergence in the ordinary and twisted cases -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u v w z

/-- Absolute convergence on every set of pairs, including the full set. Each term uses
its own label for the proper operators. The sum allows any reference label. -/
def ProperFamily.SumsAtRadius {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w} (R : ProperFamily D B κ)
    (h : ProperInputs.{w}) [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))] : Prop :=
  ∀ (C : ArchCartanFrame F G D.hsmooth) (L : AdelicLevels F G)
    (V : Finset (Langlands.Global.FinitePlace F))
    (pairs : Set (CanonicalInfinitesimalCharacter F G D.hsmooth ×
      (LevelHeckeAlgebra ℂ (L.away V).subgroup →ₐ[ℂ] ℂ)))
    (f : AdelicGroupPoints F G → ℂ) (_ : IsRestrictedTensor D.hsmooth L.L V f)
    (hf : Integrable f Measure.haar) (b : ℝ),
    let label := heckeLabel D.hsmooth V (L.away V)
    let radius := infinitesimalRadius F G D.hsmooth C
    let term := fun i : {a // a ∈ pairs ∧ radius a.1 = b} =>
      coefficient (label i.val) L.L V B (R.terms h (label i.val) L.L V) hf 0
    Summable (fun i => ‖term i‖) ∧ ∀ s : Label F G D.hsmooth,
      HasSum term (atRadius L.L V B (R.terms h s L.L V) hf (label '' pairs) radius b)

/-- Separation for every proper family, the grouped ordinary Arthur component, and
simultaneous realizations with the same sources, including the pinned twists. -/
def DiscreteSeparationStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w} (R : ProperFamily D B κ)
    (h : ProperInputs.{w}) [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))],
      R.Separates.{u,w,z} h ∧ R.SumsAtRadius h) ∧
  (∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) {d : ℕ} (_ : SmoothOfRelativeDimension d G.X.hom)
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] (e : RealCharacterDual F G ≃L[ℝ] A),
    ∃ (D : InductionData F G) (κ : Type) (R : ProperFamily D (ordinaryDatum hG e) κ)
      (h : ProperInputs.{0}) (m : Fintype κ) (n : ∀ l, Fintype (RegularClass (R.levi l))),
      letI := m
      letI := n
      D.d = d ∧ HasCommonIwasawa D ∧ GivesArthurComponent.{u,0,z} R h ∧
      R.Separates.{u,0,z} h ∧
      ∀ {C : Type v} [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
        [MeasurableSpace C] [BorelSpace C] (B : Datum hG C) (σ : G ≅ G),
        (∀ g, B.θ g = AdelicGroupPoints.map F G G σ.hom g) → Continuous B.ω →
        (∀ g ∈ AdelicGroupPoints.rationalSubgroup F G, B.ω g = 1) →
          R.SeparatesTwist.{u,v,z} h B) ∧
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (hn : 0 < n),
    let G := Pinned.group F n
    ∃ (D : InductionData F G) (e : RealCharacterDual F G ≃L[ℝ] ℝ)
      (κ : Type) (R : ProperFamily D (ordinaryDatum D.hG e) κ)
      (h : ProperInputs.{0}) (m : Fintype κ) (r : ∀ l, Fintype (RegularClass (R.levi l))),
      letI := m
      letI := r
      D.d = n * n ∧ HasCommonIwasawa D ∧ GivesArthurComponent.{0,0,z} R h ∧
      R.Separates.{0,0,z} h ∧ R.SeparatesTwist.{0,0,z} h (Pinned.datum F n hn)

end Langlands.Stabilization.Spectral
