import Langlands.Stabilization.Spectral.UniformSeparation

/-! # Separation and absolute convergence from canonical discrete traces -/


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

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u v w z

namespace ProperFamily

/-- The ambient canonical trace and one canonical trace per proper Levi. -/
def HasCanonicalTraces {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w} (R : ProperFamily D B κ) : Prop :=
  CanonicalDiscreteTraceClass D.hG ∧
    ∀ l, CanonicalDiscreteTraceClass (R.P l).r.isCompatible.levi.isConnectedReductive

/-- Separate at every label and sum those very coefficients over the invariant
pairs of a given radius. The reference label in `atRadius` is arbitrary. -/
def Separates {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w} (R : ProperFamily D B κ)
    (h : ProperInputs.{w}) [Fintype κ] [∀ l, Fintype (RegularClass (R.levi l))] : Prop :=
  SeparatesAtEveryLabel.{u,w,z} R h ∧
    ∀ (C : ArchCartanFrame F G D.hsmooth) (L : AdelicLevels F G)
      (V : Finset (Langlands.Global.FinitePlace F)),
    let K := CanonicalSelectedTrace.outside (G := G) L.L V
    (∀ k, B.θ k ∈ K ↔ k ∈ K) → (∀ k ∈ K, B.ω k = 1) →
    ∀ (f : AdelicGroupPoints F G → ℂ) (_ : IsRestrictedTensor D.hsmooth L.L V f)
      (hf : Integrable f Measure.haar) (b : ℝ),
      let label := heckeLabel D.hsmooth V (L.away V)
      let pairs := {a | IsInvariantLabel V B.θ B.ω (label a)}
      let radius := infinitesimalRadius F G D.hsmooth C
      let term := fun i : {a // a ∈ pairs ∧ radius a.1 = b} =>
        coefficient (label i.val) L.L V B (R.terms h (label i.val) L.L V) hf 0
      Summable (fun i => ‖term i‖) ∧ ∀ s : Label F G D.hsmooth,
        HasSum term (atRadius L.L V B (R.terms h s L.L V) hf (label '' Set.univ) radius b)

/-- Only the regular classes and their transport data have to be varied. -/
def SeparatesTwist {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {D : InductionData F G} {B₀ : Datum D.hG A} {κ : Type} [Fintype κ]
    (R : ProperFamily D B₀ κ) (h : ProperInputs.{0})
    {C : Type v} [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
    [MeasurableSpace C] [BorelSpace C] (B : Datum D.hG C) : Prop :=
  ∃ (T : ProperFamily D B κ) (n : ∀ l, Fintype (RegularClass (T.levi l))),
    letI := n
    T.M = R.M ∧ HEq T.P R.P ∧ (∀ l, HEq (T.source h l).ρ (R.source h l).ρ) ∧
      T.Separates.{v,0,z} h

end ProperFamily

/-- Simultaneous ordinary and twisted formulas, including the pinned involution,
under only the canonical discrete trace hypotheses for a fixed finite list. -/
def CanonicalSeparationStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) {d : ℕ} (_ : SmoothOfRelativeDimension d G.X.hom)
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] (e : RealCharacterDual F G ≃L[ℝ] A),
    ∃ (D : InductionData F G) (κ : Type) (R : ProperFamily D (ordinaryDatum hG e) κ)
      (h : ProperInputs.{0}) (m : Fintype κ) (n : ∀ l, Fintype (RegularClass (R.levi l))),
      letI := m
      letI := n
      D.d = d ∧ HasCommonIwasawa D ∧ (R.HasCanonicalTraces →
        R.Separates.{u,0,z} h ∧
        ∀ {C : Type v} [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
          [MeasurableSpace C] [BorelSpace C] (B : Datum hG C) (σ : G ≅ G),
          (∀ g, B.θ g = AdelicGroupPoints.map F G G σ.hom g) → Continuous B.ω →
          (∀ g ∈ AdelicGroupPoints.rationalSubgroup F G, B.ω g = 1) →
            R.SeparatesTwist.{u,v,z} h B)) ∧
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (hn : 0 < n),
    let G := Pinned.group F n
    ∃ (D : InductionData F G) (e : RealCharacterDual F G ≃L[ℝ] ℝ)
      (κ : Type) (R : ProperFamily D (ordinaryDatum D.hG e) κ)
      (h : ProperInputs.{0}) (m : Fintype κ) (r : ∀ l, Fintype (RegularClass (R.levi l))),
      letI := m
      letI := r
      D.d = n * n ∧ HasCommonIwasawa D ∧ (R.HasCanonicalTraces →
        R.Separates.{0,0,z} h ∧ R.SeparatesTwist.{0,0,z} h (Pinned.datum F n hn))

end Langlands.Stabilization.Spectral
