import Langlands.Endoscopy.GlobalPacket.Exhaustion.PacketComparison
import Langlands.Stabilization.Global.HeckeExhaustion

/-! # Assembly of the restricted packet sums in the ordinary discrete spectrum -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet
open Langlands.Endoscopy.Parameter.GlobalGL
open scoped Classical

universe s u a b e v p r g d w

/-- Data of one restricted packet, with integrated actions for its occurrences. -/
structure OccurrenceModel {F : Type} [Field F] [NumberField F] (X : HeckeStage F)
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (σ : HeckeData.Symmetries F X.G) where
  L : Place F → Type v
  [localGroup : ∀ v, AddCommGroup (L v)]
  Irr : Place F → Type p
  P : ∀ v, PairedPacket.{p,v,r} (Irr v) (L v)
  U : ∀ v, Set (P v).Occ
  Γ : Type g
  [globalGroup : AddCommGroup Γ]
  [finiteGroup : Fintype Γ]
  loc : ∀ v, Γ →+ L v
  ε : AddChar Γ ℂ
  C : Type d
  [copies : Fintype C]
  π : RestrictedOccurrences (P := P) U → TestAction.{w} (HeckeDiscrete.volume X) (X.D.symmetric σ)

attribute [instance] OccurrenceModel.localGroup OccurrenceModel.globalGroup
  OccurrenceModel.finiteGroup OccurrenceModel.copies

namespace OccurrenceModel
variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] {σ : HeckeData.Symmetries F X.G}
  (O : OccurrenceModel.{v,p,r,g,d,w} X σ)

abbrev Index := SelectedCopies (P := O.P) O.U O.loc O.ε O.C
abbrev rep (i : O.Index) := O.π i.2.val
abbrev space := lp (fun i : O.Index => (O.rep i).V) 2

/-- The weighted endoscopic identity before subtracting the proper terms,
with the same level representative in both contributions. -/
def Matches (D : HeckeDiscrete X) {Q : Type} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q)
    {A : Type a} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type b} (H : HeckeLevi X A κ)
    [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))]
    (I : X.D.space →ₗ[ℂ] ℂ) {E : Type e} (B : HeckeSystem X E) (Y' : B.Classes) : Prop :=
  let M := fun f : X.D.symmetric σ => D.operator q t c ⟨f.val, f.property.1⟩
  (∀ i g x, ‖(O.π i).π g x‖ = ‖x‖) ∧
  (∀ f g, ∃ h, M h = M f * M g ∧ ∀ i, (O.π i).act h = (O.π i).act f * (O.π i).act g) ∧
  (∀ f, ∃ h, M h = star (M f) ∧ ∀ i, (O.π i).act h = star ((O.π i).act f)) ∧
  ∃ W : Set ↥(X.D.symmetric σ), Submodule.span ℂ W = ⊤ ∧
    ∀ f ∈ W, ∃ (S : Finset (FinitePlace F)) (h : X.V ⊆ S) (l : X.Level S) (y : B.Tests)
      (T : Finset (Place F)) (z : ∀ v, (O.P v).Occ → ℂ),
      let N := D.level S h
      let Z := fun s : O.Γ => ∏ v ∈ T, ∑ i : (O.P v).Occ, (O.P v).pairing i (O.loc v s) * z v i
      l.val = f.val ∧ H.AtRadius N t I ∧ B.Matching S l y ∧
      (∀ v, v ∉ T → ∃! i, i ∈ O.U v) ∧
      (∀ v, v ∉ T → ∀ i ∈ O.U v, (O.P v).pairing i = 1) ∧
      (∀ i, (∀ v, v ∉ T → i.val.occ v ∈ O.U v) →
        operatorTrace ((O.π i).act f) = ∏ v ∈ T, z v (i.val.occ v)) ∧
      (∀ i, (∃ v, v ∉ T ∧ i.val.occ v ∉ O.U v) → operatorTrace ((O.π i).act f) = 0) ∧
      (∑ e ∈ B.active S, B.iota e *
        (B.Y e).component (q ∘ (B.M e).T.transfer.val) (Y' e) c (y e)) =
        projectedTrace O.C O.ε Z + H.remainder N (N.fibre (q ∘ classOf) t c) l

end OccurrenceModel

/-- Sum the sign-selected occurrences and their copies over the linear parameters.
The isometry identifies each parameter space with exactly its closed summand. -/
def GlobalAssemblyStatement : Prop :=
  PacketComparisonStatement.{u,a,b,e,0,v,p,r,g,d,w} →
  TraceMatchStatement.{0,max d r w} → TraceEquivalenceStatement.{0,max d r w} →
  SumEquivalenceStatement.{0,max d r,w} → HeckeEquivalenceStatement.{u,max d r,w,0} →
  PacketProjectionStatement.{0,v,p,r,g,d} →
  HeckePartitionStatement.{0} → HeckeLevelsStatement → HeckeDiscreteStatement.{0} →
  FixedRadiusStatement.{a,0,b} → HeckeJointStatement.{a,0,b,0} →
  HeckeOrdinaryStatement.{a} → HeckeSplitStatement.{a,b,0,e} →
  HeckeExhaustionStatement.{s,e} → HeckeMultiplicityStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {U : CuspidalData.{s}} {N : ℕ} (G : HeckeSimple F K U N),
    Function.Injective G.P.c → G.Exhaustive → G.D.CommonNorms →
    (∀ S h, (G.D.level S h).Characters G.D.reductive) →
    (∀ S h, (G.D.level S h).Full G.D.reductive) →
  ∀ {n : ℕ} {smooth : SmoothOfRelativeDimension n G.X.G.X.hom},
    CountedDiscreteSpectrum smooth
      (canonicalL2RightAction F G.X.G centralSplitTorusCharacter.{0} G.D.reductive) →
  ∀ {A : Type a} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] [Subsingleton A] {κ : Type b} (H : HeckeLevi G.X A κ)
    [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))], H.Ordinary →
  ∀ (I : ℝ → G.X.D.space →ₗ[ℂ] ℂ) (R : ℝ → G.X.U.LevelParts G.X.D)
    {E : Type e} (B : HeckeSystem G.X E) (Y' : ℝ → B.Classes)
    (O : LinearParameters U N → OccurrenceModel.{v,p,r,g,d,w} G.X G.σ)
    {J : Type u} (V : J → Finset (FinitePlace F)) (k : J → G.X.D.symmetric G.σ),
    ApproximatesLocalKernels Measure.haar V (fun j => (k j).val) →
    (∀ ψ, let t := G.P.t ψ
          ExpandsAt G.X.V (I t) (R t) ∧ Expands G.X.V (I t) (R t) (G.invariant t) ∧
          B.ClassIdentity G.T.transfer.val (G.invariant t) (Y' t) ∧
          (O ψ).Matches G.D G.T.transfer.val t (G.P.c ψ) H (I t) B (Y' t)) →
    G.Decomposition ∧
    (∀ ψ (f : G.X.D.symmetric G.σ),
      let a : G.X.D.space := ⟨f.val, f.property.1⟩
      let tr := operatorTrace (G.D.operator G.T.transfer.val (G.P.t ψ) (G.P.c ψ) a)
      HasSum (fun i => operatorTrace (((O ψ).rep i).act f)) tr ∧
      HasSum (fun b : G.selected ψ => (G.D.mult b.val : ℂ) * G.D.character b.val a) tr) ∧
    ∃ Ue : G.discrete ≃ₗᵢ[ℂ] lp (fun ψ => (O ψ).space) 2,
      (∀ ψ, Set.range (fun y : (O ψ).space => Ue.symm (lp.single 2 ψ y)) =
        (G.inside ψ : Set G.discrete)) ∧
      ∀ (f : G.X.D.symmetric G.σ) (x : G.discrete),
        let T := canonicalIntegratedAction F G.X.G G.D.reductive f.val
          (G.D.test ⟨f.val, f.property.1⟩)
        (summandCompression G.discrete T x).val = T x.val ∧
        ∀ ψ i, Ue (summandCompression G.discrete T x) ψ i =
          ((O ψ).rep i).act f (Ue x ψ i)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
