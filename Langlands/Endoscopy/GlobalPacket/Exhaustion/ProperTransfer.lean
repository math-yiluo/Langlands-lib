import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalAssembly
import Langlands.Stabilization.StandardModel.LevelComparison

/-! # Transfer at a proper label from the individual inducing and stable terms -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 5800
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Langlands.HarmonicAnalysis Langlands.Stabilization.StandardModel Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter FibreComparison
open Langlands.Endoscopy.Parameter.GlobalGL Packet
open Langlands.Stabilization
universe v p r g d w m n u₁ u₂ u₃ o

namespace LocalPacket

/-- Individual trace sums for the regular classes of each proper Levi, and
stable terms classified by lifts and outer cosets. The full system includes
an active self-datum of weight one. -/
def LiftedAt {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (M : LocalPacket.{v,p,r,g,d,w} X) (D : HeckeDiscrete X)
    {Q : Type} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi X A κ)
    [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
    {J : Type} (B : HeckeSystem X J) (Y : B.Classes) (σ : HeckeData.Symmetries F X.G)
    {S : Finset (FinitePlace F)} (h : X.V ⊆ S) : Prop :=
  IsEmpty M.C ∧
  ∃ (W₀ : Type m) (_ : Group W₀) (P : Type n) (_ : Group P)
    (L₀ : MatrixLGroup W₀) (ψ : ParameterImage L₀ P) (p₀ : FinitePlace F)
    (R : ComponentForms ψ X.D σ p₀) (hs : FinitePlaceProductStatement)
    (ha : AdjointSignStatement.{m,n,0}) (hσ : SigmaStatement) (T : Fibres R)
    (O : Type o) (_ : Group O) (H₀ : Subgroup O) (e₀ : J),
    Descends R hs T ∧ OccurrenceModel.BalancedFactors R ∧
    e₀ ∈ B.active S ∧ B.iota e₀ = 1 ∧
    let δ := D.level S h
    let I := (R.terms hs ha).S
    let sign := fun x : I => (((R.terms hs ha).sign x : ℤ) : ℂ)
    ∀ (l : X.Level S) (hl : l.val ∈ X.D.symmetric σ),
      let f : X.D.symmetric σ := ⟨l.val, hl⟩
      Nonempty (LevelComparison.RegularAt.{u₁,u₂,0,0} H δ (δ.fibre (q ∘ classOf) t c) l
        (I := I) T.weyl H₀.index 1 sign (fun x j => T.op x j f)) ∧
      ∃ y : B.Tests, B.Matching S l y ∧
        let value := fun e => (B.Y e).component (q ∘ (B.M e).T.transfer.val) (Y e) c (y e)
        Nonempty (LevelComparison.EllipticAt.{u₁,u₂,u₃,0} (B.active S) B.iota value
          (I := I) R.barred.group T.reps hσ.constants H₀.index 1
          (R.barred.proj ψ.distinguished).val ψ.s sign (fun x s => T.endo x s f))

end LocalPacket

/-- With no ambient copies the self-datum retains its stable value. Both
regroupings use the index of the same subgroup of the outer group. -/
def ProperTransferStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (M : LocalPacket.{v,p,r,g,d,w} X) (D : HeckeDiscrete X)
    {Q : Type} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi X A κ)
    [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    {J : Type} (B : HeckeSystem X J) (Y : B.Classes) (σ : HeckeData.Symmetries F X.G)
    {S : Finset (FinitePlace F)} (h : X.V ⊆ S),
    M.LiftedAt.{v,p,r,g,d,w,m,n,u₁,u₂,u₃,o} D q t c H B Y σ h →
    M.ProperAt.{v,p,r,g,d,w,m,n} D q t c H B Y σ h

end Langlands.Endoscopy.GlobalPacket.Exhaustion
