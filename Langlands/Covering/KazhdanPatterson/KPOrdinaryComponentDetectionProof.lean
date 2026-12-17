import Langlands.Covering.KazhdanPatterson.KPOrdinaryComponentDetectionStatement
import Langlands.Covering.KazhdanPatterson.KPOrdinaryComponentWeightProof
import Langlands.Covering.KazhdanPatterson.KPLinearFactorTransport
import Langlands.Representation.Unitary.FinitePlaceFactorOccurrenceProof
import Langlands.TraceFormula.L2Factorization.FiniteClauses

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5200000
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
open IsotypicTrace

/-- Choose the ordinary local factors in completion coordinates and detect
nonvanishing of each character by a single nonzero trace weight. -/
theorem kpOrdinaryComponentDetection : KPOrdinaryComponentDetectionStatement := by
  intro K _ _ V H R Fv G e he j
  let : ∀ p, MeasurableSpace (G p) := fun _ => borel _
  have : ∀ p, BorelSpace (G p) := fun _ => ⟨rfl⟩
  intro m hm A P hPA hi
  let GLG := GroupScheme.GeneralLinear.groupScheme (Fin (1 + 1)) (CommRingCat.of K)
  let hGL := isConnectedReductive_generalLinear K (Fin (1 + 1))
  let c := fun v => kpLinearCompletionChart v (e v) (he v).1 (he v).2 1
  have : CompleteSpace P := hi.1.completeSpace_coe
  have : ∀ v : Global.FinitePlace K, TotallyDisconnectedSpace (PlaceGroupPoints K GLG (.inr v)) :=
    fun v => (c v).toHomeomorph.symm.totallyDisconnectedSpace
  have hlocal (p : V) : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ (G p) W), IsAdmissible τ ∧ τ.IsIrreducible ∧
      ∃ J : W →ₗ[ℂ] H, J ≠ 0 ∧ LinearMap.range J ≤ P ∧ IsOccurrence R (j p) τ J := by
    obtain ⟨W, _, _, ρ, hρ, hρi, k, hk, hkρ⟩ := L2Factorization.exists_finite_factor
      K GLG hGL P hi finitePlaceFactorOccurrence p.val
    let d := (c p.val).symm
    refine ⟨W, inferInstance, inferInstance, ρ.comp d.toMulEquiv.toMonoidHom,
      UnitaryOccurrence.isAdmissible_comp d hρ, UnitaryOccurrence.isIrreducible_comp d.toMulEquiv hρi,
      P.subtype.comp k, ?_, ?_, ?_⟩
    · intro h
      exact hk (LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun h x))
    · rintro _ ⟨x, rfl⟩
      exact (k x).property
    · intro g x
      exact congrArg Subtype.val (hkρ (d g) x)
  choose W hW hM τ hτ hI ho using hlocal
  obtain ⟨f₀, hf₀, hw⟩ := kpOrdinaryComponentWeight K V e he m A P hPA hi W τ hτ hI ho
  refine ⟨W, hW, hM, τ, hτ, hI, ho, f₀, hf₀, ?_⟩
  intro L hL ht f
  refine ⟨hw L hL ht f, ?_⟩
  intro hn p hz
  apply hn
  rw [hw L hL ht f, Finset.prod_eq_zero (Finset.mem_univ p) hz, mul_zero]

end Langlands.KazhdanPatterson
