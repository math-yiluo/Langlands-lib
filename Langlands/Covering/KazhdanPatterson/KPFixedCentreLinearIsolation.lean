import Langlands.Covering.KazhdanPatterson.KPLinearFactorTransport
import Langlands.Automorphic.GeneralLinearDiscreteCuspidalHeckeIsolationProof
import Langlands.TraceFormula.GroupSchemeL2RestrictedTraceFactorizationProof

/-! # Isolation of the linear cuspidal closure by local occurrences -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis
open DiscreteHeckeIsolation GeneralLinearLocalChart ArchimedeanGL GroupSchemeFunctions
open Langlands.Correspondence CompletionPadic

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p

open OperatorDeterminantSlice
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

set_option quotPrecheck false
attribute [local instance] kpLinearFactorsCuspidalComplete associatedSpectrumLocalGroup
open Filter NumberField IsDedekindDomain
attribute [local instance] GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionValuativeRel
  GlobalClassFieldTheory.Reciprocity.finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r+1))
local notation "L" => Lp ℂ 2 (canonicalMeasure K GLG)
local notation "U" => integralOpenSubgroup K r
local notation "hU" => isCompact_integralOpenSubgroup K r
local notation "μ" => localHaar K r
local notation "μ∞" => archimedeanChartHaar (GeneralLinearGroupPoints.infiniteHomeomorph K (r+1))
local notation "D" => RestrictedTraceSummand hGL U hU μ μ∞
local notation "F" => fun v : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K v).Completion

/-- One and the same ordinary local model is a component of the cuspidal
source and admits a nonzero intertwiner into the indicated canonical subspace. -/
def HasKPLinearOccurrence (S : CuspidalOperatorRealization K r) (v : Global.FinitePlace K)
    (e : FiniteCompletion K v ≃+* (F) v) (P : Submodule ℂ L) : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
    (π : Representation ℂ (GeneralLinear (r+1) ((F) v)) W),
    IsAdmissible π ∧ π.IsIrreducible ∧
    IsCuspidalRealizationLocalComponent S v (π.comp (Matrix.GeneralLinearGroup.map e.toRingHom)) ∧
    ∃ j : W →ₗ[ℂ] L, j ≠ 0 ∧ LinearMap.range j ≤ P ∧ ∀ g x,
      j (π (Matrix.GeneralLinearGroup.map e.toRingHom g) x) = canonicalL2LocalAction K r v g (j x)

variable (S : KPLinearIndex K r) {P : Submodule ℂ (Lp ℂ 2 (canonicalMeasure K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K))))} (v : Global.FinitePlace K)

/-- The nonzero occurrence identifies the two local factors. -/
theorem HasKPLinearOccurrence.equiv [CompleteSpace P] (B : D P)
    {e : FiniteCompletion K v ≃+* (F) v} (he : Continuous e ∧ Continuous e.symm)
    (h : HasKPLinearOccurrence S.val v e P) :
    Nonempty ((B.ρ v).Equiv ((kpLinearFactors S).ρ v)) := by
  obtain ⟨W,_,_,π,ha,hi,ht,j,hj,hjp,hjv⟩ := h
  let E := kpLinearCompletionChart v e he.1 he.2 r
  have hs := isAdmissible_comp_continuousMulEquiv π E ha
  have hi' := (isIrreducible_comp_continuousMulEquiv_iff π E).mpr hi
  obtain ⟨a⟩ := kpLinearFactors_equiv S v _ ht hs.1 hi'
  obtain ⟨b,hb⟩ := B.localIsotypy v W (π.comp E.toMonoidHom) hs.1 hi' j hj hjp (by
    intro g x
    let T := localGLHomeomorph K (r+1) (Sum.inr v)
    have h' := hjv (T g) x
    change j (π (E g) x) = canonicalL2RightAction K GLG centralSplitTorusCharacter hGL
      (ofPlace K GLG (.inr v) (T.symm (T g))) (j x) at h'
    rw [ContinuousMulEquiv.symm_apply_apply] at h'
    exact h')
  let b' : Representation.Equiv (π.comp E.toMonoidHom) (B.ρ v) := Representation.Equiv.mk b
    (fun g => LinearMap.ext (hb g))
  exact ⟨b'.symm.trans a⟩

private theorem corner_eq [CompleteSpace P] (B : D P)
    (hb : B.fixedDim v = 1) (ha : (kpLinearFactors S).fixedDim v = 1)
    (e : (B.ρ v).Equiv ((kpLinearFactors S).ρ v)) :
    B.character v hb = (kpLinearFactors S).character v ha := by
  let A := kpLinearFactors S
  have : Nontrivial (fixedVectors (B.ρ v) (U v).toSubgroup) := Module.nontrivial_of_finrank_eq_succ hb
  obtain ⟨x,hx⟩ := exists_ne (0 : fixedVectors (B.ρ v) (U v).toSubgroup)
  ext a
  have h := Hecke.cornerAction_equiv (μ v) (B.ρ v) (B.admissible v).1 (U v) (hU v)
    (A.admissible v).1 e a x
  rw [B.character_on_factor v hb, map_smul, A.character_on_factor v ha] at h
  exact smul_left_injective ℂ ((fixedVectorsEquiv e (U v).toSubgroup).map_ne_zero_iff.mpr hx) h

/-- A discrete linear summand with these occurrences almost everywhere
is precisely the cuspidal closure. The summand need not be assumed cuspidal. -/
theorem eq_cuspidalClosure_of_kpLinearOccurrence
    (e : ∀ u : Global.FinitePlace K, FiniteCompletion K u ≃+* (F) u)
    (he : ∀ u, Continuous (e u) ∧ Continuous (e u).symm)
    (hi : IsIrreducibleSubrepresentation (canonicalL2RightAction K GLG centralSplitTorusCharacter hGL) P)
    (h : ∀ᶠ u in cofinite, HasKPLinearOccurrence S.val u (e u) P) :
    P = cuspidalRealizationClosure K r S.val := by
  let : CompleteSpace P := hi.1.completeSpace_coe
  obtain ⟨B⟩ := nonempty_generalLinearRestrictedTraceSummand K r
    groupSchemeL2RestrictedTraceFactorization P hi
  let A := kpLinearFactors S
  obtain ⟨T,hT,hT'⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence K r S.val
  obtain ⟨R,hR⟩ := S.val.exists_presentation_of_finiteSlice T hT hT'
  obtain ⟨χ, hχ, hSχ⟩ := cuspidalSplitCentreUnitaryCentralCharacter K r S.val S.property
  let b := OperatorDeterminantSlice.unitaryForm K (r + 1) S.val.realization (Nat.succ_ne_zero r)
    S.val.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band K S.val)
  have hb : ComputesBandInnerProduct S.val.realization b :=
    OperatorDeterminantSlice.unitaryForm_inner K (r + 1) S.val.realization (Nat.succ_ne_zero r)
      S.val.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band K S.val)
  have hj := exists_canonicalRealizationCompletion K r S.val χ hχ hSχ b hb
    (hasPositiveDescent_of_isTrivialOnSplitCentre K r S.val S.property)
  classical
  have hfin := eventually_cofinite.mp h
  let Y := A.bad ∪ B.bad ∪ hfin.toFinset
  have ha : A.HasFixedLinesOutside Y := fun u hu => A.fixed_line u (fun h' => hu (by simp [Y,h']))
  have hc : B.HasFixedLinesOutside Y := fun u hu => B.fixed_line u (fun h' => hu (by simp [Y,h']))
  refine eq_cuspidalRealizationClosure_of_same_sphericalCharacters A hj R (fun u => (hR u).1)
    generalLinearDiscreteCuspidalHeckeIsolation S.property rfl B hi Y ha hc ?_
  intro u hu
  have ho : HasKPLinearOccurrence S.val u (e u) P := by
    by_contra hn
    exact hu (Finset.mem_union_right _ (hfin.mem_toFinset.mpr hn))
  obtain ⟨E⟩ := ho.equiv S u B (he u)
  unfold RestrictedTraceSummand.sphericalCharacter
  rw [corner_eq S u B (hc u hu) (ha u hu) E]

end Langlands.KazhdanPatterson
