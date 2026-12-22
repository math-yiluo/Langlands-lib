import Langlands.Endoscopy.GlobalPacket.Exhaustion.HeckeEquivalence
import Langlands.Endoscopy.GlobalPacket.Exhaustion.PacketProjection
import Langlands.Stabilization.Global.HeckeSplit
import Langlands.Stabilization.Global.HeckeTraceClass

/-! # Restricted packet realization after subtraction of the proper Levi terms -/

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

universe u a b e q v p r g d w

/-- The index includes the copies, the local occurrence choices, the
unramified condition and equality of global component characters. -/
abbrev SelectedCopies {V : Type} {B : V → Type v} [∀ v, AddCommGroup (B v)]
    {Irr : V → Type p} {P : ∀ v, PairedPacket.{p,v,r} (Irr v) (B v)}
    (U : ∀ v, Set (P v).Occ) {G : Type g} [AddCommGroup G]
    (loc : ∀ v, G →+ B v) (ε : AddChar G ℂ) (C : Type d) :=
  C × {π : RestrictedOccurrences (P := P) U // π.val.pairing loc = ε}

/-- Compare the actual fibre with restricted packet occurrences, from
stabilized tensor identities before the proper terms are removed. -/
def PacketComparisonStatement : Prop :=
  TraceMatchStatement.{0,max d r w} → TraceEquivalenceStatement.{0,max d r w} →
  SumEquivalenceStatement.{0,max d r,w} → HeckeEquivalenceStatement.{u,max d r,w,q} →
  PacketProjectionStatement.{0,v,p,r,g,d} →
  HeckePartitionStatement.{q} → HeckeLevelsStatement → HeckeDiscreteStatement.{q} →
  FixedRadiusStatement.{a,0,b} → HeckeJointStatement.{a,0,b,q} →
  HeckeOrdinaryStatement.{a} → HeckeSplitStatement.{a,b,q,e} →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)
    {Q : Type q} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q),
    D.CommonNorms → (∀ S h, (D.level S h).Characters D.reductive) →
    (∀ S h, (D.level S h).Full D.reductive) →
  ∀ {n : ℕ} {smooth : SmoothOfRelativeDimension n X.G.X.hom},
    CountedDiscreteSpectrum smooth
      (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive) →
  ∀ {A : Type a} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] [Subsingleton A] {κ : Type b} (H : HeckeLevi X A κ)
    [Fintype κ] [∀ l, Fintype (RegularClass (H.family.levi l))], H.Ordinary →
  ∀ (I : X.D.space →ₗ[ℂ] ℂ) (R : X.U.LevelParts X.D) (Y : X.U.ClassParts X.D)
    {E : Type e} (B : HeckeSystem X E) (Y' : B.Classes),
    ExpandsAt X.V I R → Expands X.V I R Y → B.ClassIdentity q Y Y' →
  ∀ {L : Place F → Type v} [∀ v, AddCommGroup (L v)] {Irr : Place F → Type p}
    (P : ∀ v, PairedPacket.{p,v,r} (Irr v) (L v)) (U : ∀ v, Set (P v).Occ)
    {G : Type g} [AddCommGroup G] [Fintype G] (loc : ∀ v, G →+ L v)
    (ε : AddChar G ℂ) (C : Type d) [Fintype C] (σ : HeckeData.Symmetries F X.G)
    (π : RestrictedOccurrences (P := P) U → TestAction.{w} (HeckeDiscrete.volume X) (X.D.symmetric σ))
    {J : Type u} (V : J → Finset (FinitePlace F)) (k : J → X.D.symmetric σ),
    let M := fun f : X.D.symmetric σ => D.operator q t c ⟨f.val, f.property.1⟩
    ApproximatesLocalKernels Measure.haar V (fun j => (k j).val) →
    (∀ i g x, ‖(π i).π g x‖ = ‖x‖) →
    (∀ f g, ∃ h, M h = M f * M g ∧ ∀ i, (π i).act h = (π i).act f * (π i).act g) →
    (∀ f, ∃ h, M h = star (M f) ∧ ∀ i, (π i).act h = star ((π i).act f)) →
  ∀ W : Set ↥(X.D.symmetric σ), Submodule.span ℂ W = ⊤ →
    (∀ f ∈ W, ∃ (S : Finset (FinitePlace F)) (h : X.V ⊆ S) (l : X.Level S) (y : B.Tests)
      (T : Finset (Place F)) (z : ∀ v, (P v).Occ → ℂ),
      let N := D.level S h
      let Z := fun s : G => ∏ v ∈ T, ∑ i : (P v).Occ, (P v).pairing i (loc v s) * z v i
      l.val = f.val ∧ H.AtRadius N t I ∧ B.Matching S l y ∧
      (∀ v, v ∉ T → ∃! i, i ∈ U v) ∧ (∀ v, v ∉ T → ∀ i ∈ U v, (P v).pairing i = 1) ∧
      (∀ i, (∀ v, v ∉ T → i.val.occ v ∈ U v) →
        operatorTrace ((π i).act f) = ∏ v ∈ T, z v (i.val.occ v)) ∧
      (∀ i, (∃ v, v ∉ T ∧ i.val.occ v ∉ U v) → operatorTrace ((π i).act f) = 0) ∧
      (∑ e ∈ B.active S, B.iota e *
        (B.Y e).component (q ∘ (B.M e).T.transfer.val) (Y' e) c (y e)) =
        projectedTrace C ε Z + H.remainder N (N.fibre (q ∘ classOf) t c) l) →
    let Occ := SelectedCopies (P := P) U loc ε C
    (∀ f, HasSum (fun i : Occ => operatorTrace ((π i.2.val).act f)) (operatorTrace (M f))) ∧
    ∃ e : SelectedTrace.space (D.parts q t c) ≃ₗᵢ[ℂ] lp (fun i : Occ => (π i.2.val).V) 2,
      ∀ f x i, e (M f x) i = (π i.2.val).act f (e x i)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
