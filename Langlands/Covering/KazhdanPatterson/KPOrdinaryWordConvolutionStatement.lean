import Langlands.Covering.KazhdanPatterson.KPJointLinearTame
import Langlands.Covering.KazhdanPatterson.KPJointLinearInsertion
import Langlands.Covering.KazhdanPatterson.KPTraceLinearCoordinates
import Langlands.Covering.KazhdanPatterson.KPArchJointCoordinates

/-! # Ordinary convolution for an outside word -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 320000
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic Langlands.TraceFormula Langlands.HarmonicAnalysis
open DiscreteHeckeIsolation GeneralLinearLocalChart ArchimedeanGL GroupSchemeFunctions
open GeneralLinearGroupPoints NumberField IsDedekindDomain CompletionPadic
open Langlands.ClassFieldTheory.Global.Artin

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)


open RankTwoMoments KPArchRadial KPTraceCoverData GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
private local instance (K : Type) [Field K] [NumberField K] (v : Global.FinitePlace K) :
    TotallyDisconnectedSpace (PlaceGroupPoints K
      (GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)) (.inr v)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K 1 v

/-- In the usual finite completion charts, the ordinary restricted action with
an outside word is the full Haar integral of a single joint test, up to the
same word scale used on the cover. -/
def KPOrdinaryWordConvolutionStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (V : Finset (Global.FinitePlace K)) (g : SmoothCompactKernel K 2)
    (f : ∀ v : V, SchwartzBruhat (GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion)),
  let F := kpLinearCompletionTests (r := 1) kpTraceCompletion kpTraceCompletion.continuous V f
  let a := g.val.val ∘ (jointCoordinates K).symm
  let t := kpJointFiniteLinear V (fun v => f v)
  let e := adelicHomeomorph K 2
  let R := canonicalL2BoundedRightAction (isConnectedReductive_generalLinear K (Fin 2))
  kpLinearRestrictedTest V g F = kpJointFullLinearTest a t ∘ e ∧
  ∀ l : List ({v // v ∉ V} × ℕ × ℤ),
  let k := kpJointFullLinearTest a (kpJointWordLinear (tameLetters l) t) ∘ e
  Continuous k ∧ HasCompactSupport k ∧
  ∀ x, ordinaryWordOperator V l (kpLinearRestrictedAction V g F x) =
    jointMomentScale V l • ∫ y, k y • R y x ∂Measure.haar

end Langlands.KazhdanPatterson
