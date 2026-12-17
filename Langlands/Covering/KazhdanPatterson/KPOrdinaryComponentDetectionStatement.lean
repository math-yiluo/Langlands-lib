import Langlands.Covering.KazhdanPatterson.KPOrdinaryDiscreteExpansionStatement
import Langlands.Covering.KazhdanPatterson.KPLinearAmbientTest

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

/-- Extract all the local factors of an ordinary summand on a finite set,
with normalized tests and character detection for every commuting operator. -/
def KPOrdinaryComponentDetectionStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (V : Finset (Global.FinitePlace K)),
  let H := CanonicalL2 K 1
  let R := canonicalL2BoundedRightAction (isConnectedReductive_generalLinear K (Fin (1 + 1)))
  let Fv := fun p : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K p).Completion
  let G := fun p : V => GeneralLinear 2 (Fv p.val)
  ∀ (e : ∀ p, FiniteCompletion K p ≃+* Fv p) (he : ∀ p, Continuous (e p) ∧ Continuous (e p).symm),
  let j := fun p : V => kpLinearTestPlace p.val (e p.val) 1
  letI : ∀ p, MeasurableSpace (G p) := fun _ => borel _
  haveI : ∀ p, BorelSpace (G p) := fun _ => ⟨rfl⟩
  ∀ (m : ∀ p, Measure (G p)) [∀ p, (m p).IsHaarMeasure]
    (A : Set (Submodule ℂ H)) (P : Submodule ℂ H), P ∈ A →
    IsIrreducibleSubrepresentation (canonicalAction K 1) P →
  ∃ (W : V → Type) (_ : ∀ p, AddCommGroup (W p)) (_ : ∀ p, Module ℂ (W p))
    (τ : ∀ p, Representation ℂ (G p) (W p)) (hτ : ∀ p, IsAdmissible (τ p)),
    (∀ p, (τ p).IsIrreducible) ∧
    (∀ p, ∃ J : W p →ₗ[ℂ] H, J ≠ 0 ∧ LinearMap.range J ≤ P ∧ IsOccurrence R (j p) (τ p) J) ∧
  let T := kpAmbientTestProduct K 1 V e he m
  ∃ f₀ : ∀ p, SchwartzBruhat (G p), (∀ p, Character.distribution (m p) (τ p) (hτ p) (f₀ p) = 1) ∧
    ∀ L : H →L[ℂ] H, (∀ p g, Commute L (R (j p g))) →
      (∀ f, IsTraceClass (ordinaryDiscrete (K := K) (T f ∘L L))) →
    ∀ f, (kpDiscreteTraceWeight A (T f ∘L L) P = kpDiscreteTraceWeight A (T f₀ ∘L L) P *
      ∏ p, Character.distribution (m p) (τ p) (hτ p) (f p)) ∧
      (kpDiscreteTraceWeight A (T f ∘L L) P ≠ 0 →
        ∀ p, Character.distribution (m p) (τ p) (hτ p) (f p) ≠ 0)

end Langlands.KazhdanPatterson
