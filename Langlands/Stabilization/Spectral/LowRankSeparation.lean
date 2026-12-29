import Langlands.Stabilization.Spectral.CanonicalSeparation

/-! # Separation and the sum over labels in low relative rank -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula.Ordinary
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

universe u v w z

/-- Canonical discrete traces and the absolute radius expansion in relative
semisimple rank at most one, including the pinned twist of GL₂. -/
def LowRankSeparationStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G), (simpleRelativeRoots fam.i fam.ν).ncard ≤ 1 →
    CanonicalDiscreteTraceClass fam.connectedReductive ∧
    ∀ {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
      [MeasurableSpace A] [BorelSpace A] {D : InductionData F G} {B : Datum D.hG A}
      {κ : Type w} (R : ProperFamily D B κ) (h : ProperInputs.{w}) [Fintype κ]
      [∀ l, Fintype (RegularClass (R.levi l))], R.Separates.{u,w,z} h) ∧
  (∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G), (simpleRelativeRoots fam.i fam.ν).ncard ≤ 1 →
    ∀ {d : ℕ} (_ : SmoothOfRelativeDimension d G.X.hom)
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] (e : RealCharacterDual F G ≃L[ℝ] A),
    ∃ (D : InductionData F G) (κ : Type) (R : ProperFamily D (ordinaryDatum D.hG e) κ)
      (h : ProperInputs.{0}) (m : Fintype κ) (n : ∀ l, Fintype (RegularClass (R.levi l))),
      letI := m
      letI := n
      D.d = d ∧ HasCommonIwasawa D ∧ R.Separates.{u,0,z} h ∧
      ∀ {C : Type v} [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
        [MeasurableSpace C] [BorelSpace C] (B : Datum D.hG C) (σ : G ≅ G),
        (∀ g, B.θ g = AdelicGroupPoints.map F G G σ.hom g) → Continuous B.ω →
        (∀ g ∈ AdelicGroupPoints.rationalSubgroup F G, B.ω g = 1) →
          R.SeparatesTwist.{u,v,z} h B) ∧
  ∀ (F : Type) [Field F] [NumberField F],
    let G := Pinned.group F 2
    ∃ (D : InductionData F G) (e : RealCharacterDual F G ≃L[ℝ] ℝ)
      (κ : Type) (R : ProperFamily D (ordinaryDatum D.hG e) κ)
      (h : ProperInputs.{0}) (m : Fintype κ) (r : ∀ l, Fintype (RegularClass (R.levi l))),
      letI := m
      letI := r
      D.d = 4 ∧ HasCommonIwasawa D ∧ R.Separates.{0,0,z} h ∧
        R.SeparatesTwist.{0,0,z} h (Pinned.datum F 2 (by decide))

end Langlands.Stabilization.Spectral
