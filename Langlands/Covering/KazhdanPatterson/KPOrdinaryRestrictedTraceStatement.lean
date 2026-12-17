import Langlands.Covering.KazhdanPatterson.KPLinearFactorTransport
import Langlands.Covering.KazhdanPatterson.KPLinearResidualLocal
import Langlands.Covering.KazhdanPatterson.KPOrdinaryDiscreteExpansionStatement
import Langlands.Covering.KazhdanPatterson.KPLinearAmbientTest
noncomputable section


set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation CompletionPadic
open Langlands.Unramified Langlands.Correspondence
open RankTwoMoments Langlands.BaseChange
open OperatorDeterminantSlice

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity RestrictedTensor
open HarmonicAnalysis
open scoped Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace LocalFieldTopology.generalLinear_secondCountableTopology

open GeneralLinearLocalChart ArchimedeanUnitary ArchimedeanGL

private local instance (K : Type) [Field K] [NumberField K] : MeasurableSpace (InfiniteAdelicGL K 2) :=
  ArchimedeanGL.borelMeasurableSpace K 2
private local instance (K : Type) [Field K] [NumberField K] : BorelSpace (InfiniteAdelicGL K 2) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K 2

/-- The volume ratio on boxes with integral finite components. -/
def KPOrdinaryHaarScale (K : Type) [Field K] [NumberField K] (c : ℝ) : Prop :=
  let GLG := GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
  let m := archimedeanChartHaar (GeneralLinearGroupPoints.infiniteHomeomorph K 2)
  0 < c ∧ ∀ W : Set (InfiniteAdelicGroupPoints K GLG),
    (Measure.haar : Measure (AdelicGroupPoints K GLG))
      {g | infinite K GLG g ∈ W ∧ ∀ p, atPlace K GLG (.inr p) g ∈ integralOpenSubgroup K 1 p} =
      m W * ENNReal.ofReal c

/-- A common Haar normalization and the actual archimedean trace on every
ordinary summand contributing to a restricted test. -/
def KPOrdinaryRestrictedTraceStatement : Prop :=
  KPRankTwoLocalResidualStatement →
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (c : ℝ),
  KPOrdinaryHaarScale K c →
  let H := CanonicalL2 K 1
  let R := canonicalL2BoundedRightAction (isConnectedReductive_generalLinear K (Fin (1 + 1)))
  let Fv := fun p : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K p).Completion
  ∀ (V : Finset (Global.FinitePlace K))
    (e : ∀ p, FiniteCompletion K p ≃+* Fv p) (he : ∀ p, Continuous (e p) ∧ Continuous (e p).symm),
  let G := fun p : V => GeneralLinear 2 (Fv p.val)
  let j := fun p : V => kpLinearTestPlace p.val (e p.val) 1
  letI : ∀ p, MeasurableSpace (G p) := fun _ => borel _
  haveI : ∀ p, BorelSpace (G p) := fun _ => ⟨rfl⟩
  let m := fun p : V => kpLinearCompletionHaar e he 1 p.val
  haveI : ∀ p, (m p).IsHaarMeasure := fun p =>
    (kpLinearCompletionChart p.val (e p.val) (he p.val).1 (he p.val).2 1).isHaarMeasure_map
      (GeneralLinearLocalChart.localHaar K 1 p.val)
  let T := fun (g : SmoothCompactKernel K 2) (f : ∀ p, SchwartzBruhat (G p)) =>
    kpLinearRestrictedAction V g (kpLinearCompletionTests e he V f)
  (∀ g f, IsTraceClass (ordinaryDiscrete (K := K) (T g f))) ∧
  ∀ (A : Set (Submodule ℂ H)) (P : Submodule ℂ H), P ∈ A →
    IsIrreducibleSubrepresentation (canonicalAction K 1) P →
    (∃ g f, kpDiscreteTraceWeight A (T g f) P ≠ 0) →
  ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : InnerProductSpace ℂ X) (_ : CompleteSpace X)
    (σ : InfiniteAdelicGL K 2 →* (X →L[ℂ] X)) (hσ : IsIrreducibleUnitaryRepresentation σ),
    (∃ J : X →ₗᵢ[ℂ] H, (∀ x, J x ∈ P) ∧ ∀ g x, J (σ g x) =
      R (ofInfinite K _ ((GeneralLinearGroupPoints.infiniteHomeomorph K 2).symm g)) (J x)) ∧
    ∀ (W : V → Type) [∀ p, AddCommGroup (W p)] [∀ p, Module ℂ (W p)]
      (τ : ∀ p, Representation ℂ (G p) (W p)) (hτ : ∀ p, IsAdmissible (τ p)),
      (∀ p, (τ p).IsIrreducible) →
      (∀ p, ∃ J : W p →ₗ[ℂ] H, J ≠ 0 ∧ LinearMap.range J ≤ P ∧ IsOccurrence R (j p) (τ p) J) →
    ∀ g f, kpDiscreteTraceWeight A (T g f) P = (c : ℂ) *
      operatorTrace (integratedKernel (leftHaarMeasure K 2) σ hσ.1 g) *
      ∏ p, Character.distribution (m p) (τ p) (hτ p) (f p)

end Langlands.KazhdanPatterson
