import Langlands.Stabilization.Spectral.UniformSeparation

/-! # Separation at each infinitesimal character and Hecke label -/

noncomputable section
set_option autoImplicit false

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

/-- At every fixed label the ordinary and twisted formulas hold on the same
inducing sources, without a trace hypothesis on a whole discrete spectrum. -/
def LabelSeparationStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ),
      ∃ (h : ProperInputs.{w}) (m : Fintype κ) (n : ∀ l, Fintype (RegularClass (R.levi l))),
        letI := m
        letI := n
        SeparatesAtEveryLabel.{u,w,z} R h) ∧
  (∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) {d : ℕ} (_ : SmoothOfRelativeDimension d G.X.hom)
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] (e : RealCharacterDual F G ≃L[ℝ] A),
    ∃ (D : InductionData F G) (κ : Type) (R : ProperFamily D (ordinaryDatum hG e) κ)
      (h : ProperInputs.{0}) (m : Fintype κ) (n : ∀ l, Fintype (RegularClass (R.levi l))),
      letI := m
      letI := n
      D.d = d ∧ HasCommonIwasawa D ∧ SeparatesAtEveryLabel.{u,0,z} R h ∧
      ∀ {C : Type v} [NormedAddCommGroup C] [InnerProductSpace ℝ C] [FiniteDimensional ℝ C]
        [MeasurableSpace C] [BorelSpace C] (B : Datum hG C) (σ : G ≅ G),
        (∀ g, B.θ g = AdelicGroupPoints.map F G G σ.hom g) → Continuous B.ω →
        (∀ g ∈ AdelicGroupPoints.rationalSubgroup F G, B.ω g = 1) →
          ∃ (T : ProperFamily D B κ) (r : ∀ l, Fintype (RegularClass (T.levi l))),
            letI := r
            T.M = R.M ∧ HEq T.P R.P ∧ (∀ l, HEq (T.source h l).ρ (R.source h l).ρ) ∧
            SeparatesAtEveryLabel.{v,0,z} T h) ∧
  ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (hn : 0 < n),
    let G := Pinned.group F n
    ∃ (D : InductionData F G) (e : RealCharacterDual F G ≃L[ℝ] ℝ)
      (κ : Type) (R : ProperFamily D (ordinaryDatum D.hG e) κ)
      (T : ProperFamily D (Pinned.datum F n hn) κ)
      (h : ProperInputs.{0}) (m : Fintype κ) (r : ∀ l, Fintype (RegularClass (R.levi l)))
      (a : ∀ l, Fintype (RegularClass (T.levi l))),
      letI := m
      letI := r
      letI := a
      D.d = n * n ∧ HasCommonIwasawa D ∧
      T.M = R.M ∧ HEq T.P R.P ∧ (∀ l, HEq (T.source h l).ρ (R.source h l).ρ) ∧
      SeparatesAtEveryLabel.{0,0,z} R h ∧ SeparatesAtEveryLabel.{0,0,z} T h

end Langlands.Stabilization.Spectral
