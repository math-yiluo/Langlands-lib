import Langlands.Stabilization.Spectral.UniformSeparation

/-! # Separation at each label in relative rank one -/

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

universe u w z

/-- A maximal split torus with a positive system having one simple root. -/
def HasOneSimpleRoot (F : Type) [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] : Prop :=
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (α : characterLattice T),
    IsMaximalSplitTorus i ∧ IsGenericCocharacter i ν ∧ simpleRelativeRoots i ν = {α}

/-- In relative rank one the canonical quotients of all proper Levis are compact,
and separation at each label holds without spectral estimates as assumptions. -/
def RankOneFixedStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w}
    (R : ProperFamily D B κ), HasOneSimpleRoot F G →
      (∀ l, CompactSpace (CanonicalQuotient F (R.M l))) ∧
      ∃ (h : ProperInputs.{w}) (m : Fintype κ) (n : ∀ l, Fintype (RegularClass (R.levi l))),
        letI := m
        letI := n
        SeparatesAtEveryLabel.{u,w,z} R h) ∧
  ∀ (F : Type) [Field F] [NumberField F],
    let G := Pinned.group F 2
    HasOneSimpleRoot F G ∧
    ∃ (D : InductionData F G) (e : RealCharacterDual F G ≃L[ℝ] ℝ)
      (κ : Type) (R : ProperFamily D (ordinaryDatum D.hG e) κ)
      (T : ProperFamily D (Pinned.datum F 2 (by decide)) κ)
      (h : ProperInputs.{0}) (m : Fintype κ) (r : ∀ l, Fintype (RegularClass (R.levi l)))
      (n : ∀ l, Fintype (RegularClass (T.levi l))),
      letI := m
      letI := r
      letI := n
      D.d = 4 ∧ HasCommonIwasawa D ∧
      T.M = R.M ∧ HEq T.P R.P ∧ (∀ l, HEq (T.source h l).ρ (R.source h l).ρ) ∧
      SeparatesAtEveryLabel.{0,0,z} R h ∧ SeparatesAtEveryLabel.{0,0,z} T h

end Langlands.Stabilization.Spectral
