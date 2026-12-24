import Langlands.Endoscopy.GlobalPacket.Exhaustion.PacketValues
import Langlands.Endoscopy.GlobalPacket.Exhaustion.JointComparison
import Langlands.Endoscopy.GlobalPacket.Exhaustion.JointSpan
import Langlands.Endoscopy.GlobalPacket.Exhaustion.SymmetricAlgebra

/-! # Joint packet comparison on the symmetric Hecke module -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000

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
universe u s a b e v p r g d w

/-- Use local packet products and weighted comparison on separated tests with
fixed finite part to get the matching conditions for the full Hecke module. -/
def JointMatchesStatement : Prop :=
  PacketValuesStatement.{v,p,r,g,d,w,u} → PureFactorsStatement.{w} → ProductTraceStatement.{w} →
  JointSpanStatement.{u,0,s,r} → SymmetricAlgebraStatement.{r,w,0} →
  HeckeLevelsStatement → HeckeKernelsStatement → SymmetricKernelsStatement →
  AdelicHeckeTestStatement → HeckePartitionStatement.{0} → HeckeDiscreteStatement.{0} →
  FixedRadiusStatement.{a,0,b} → HeckeJointStatement.{a,0,b,0} →
  HeckeOrdinaryStatement.{a} → HeckeSplitStatement.{a,b,0,e} →
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom] (D : HeckeDiscrete X)
    {Q : Type} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q),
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
    ExpandsAt X.V I R → Expands X.V I R Y → B.ClassIdentity q Y Y' → B.Admissible →
  ∀ (σ : HeckeData.Symmetries F X.G) (O : OccurrenceModel.{v,p,r,g,d,w} X σ),
    HeckeData.Covers X.U.K → LocalInvolutions X.D σ X.U.K →
  ∀ {J : Type s} [Nonempty J] (V : J → Type u) [∀ j, SeminormedAddCommGroup (V j)]
    [∀ j, NormedSpace ℂ (V j)] (S : J → Finset (FinitePlace F)) (h : ∀ j, X.V ⊆ S j)
    (test : ∀ j, V j →ₗ[ℂ] X.D.symmetric σ) (l : ∀ j, V j →ₗ[ℂ] X.Level (S j))
    (z : J → ∀ v, (O.P (.inr v)).Occ → ℂ)
    (trace : ∀ j, V j →L[ℂ] (O.InfiniteTuple → ℂ)) (W : ∀ j, Set (V j)),
    (∀ j b, (l j b).val = (test j b).val) →
    Submodule.span ℂ {f | ∃ j, ∃ b ∈ closure (Submodule.span ℂ (W j) : Set (V j)),
      test j b = f} = ⊤ →
    (∀ j, H.AtRadius (D.level (S j) (h j)) t I) →
    (∀ j, Selected.RankBound D q t c (Selected.forgetLevel (l j))) →
    (∀ j, O.WeightedProducts D q t c H B Y' (h j) (l j) (z j) (trace j) (W j)) →
    (∀ j, O.PacketProducts (S j) (test j) (z j) (trace j) (W j)) →
    (∀ j, ∀ v ∉ (Finset.univ : Finset (NumberField.InfinitePlace F)).disjSum (S j),
      ∃! i, i ∈ O.U v) →
    (∀ j, ∀ v ∉ (Finset.univ : Finset (NumberField.InfinitePlace F)).disjSum (S j),
      ∀ i ∈ O.U v, (O.P v).pairing i = 1) →
    O.Matches D q t c H I B Y'

end Langlands.Endoscopy.GlobalPacket.Exhaustion
