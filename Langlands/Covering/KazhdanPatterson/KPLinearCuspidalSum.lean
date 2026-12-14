import Langlands.Covering.KazhdanPatterson.KPLinearCanonicalAction
import Langlands.Analysis.CompressionSubspace
import Langlands.Automorphic.CuspidalRealizationClosureCuspidal
import Langlands.Automorphic.CanonicalCuspidalHilbertSum
import Langlands.Automorphic.GeneralLinearCuspidalSummandEquivalenceProof
import Langlands.Automorphic.CuspidalOperatorMultiplicityOneProof
import Langlands.TraceFormula.UnitarySchurHilbertSumProof

/-! # Indexing the canonical cuspidal Hilbert sum by linear realizations -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.PositiveRealTorus Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic Langlands.TraceFormula Langlands.Analysis
open GroupSchemeFunctions DiscreteHeckeIsolation

attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup

local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

private theorem transport_sum {E H I J : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Submodule ℂ H) [CompleteSpace C] (L : E ≃ₗᵢ[ℂ] C)
    (P : J → Submodule ℂ E) (hc : ∀ j, IsClosed (P j : Set E))
    (hs : IsHilbertSum ℂ (fun j => P j) (fun j => (P j).subtypeₗᵢ))
    (Q : I → Submodule ℂ H) (u : J → I) (hu : Function.Bijective u)
    (he : ∀ j, Q (u j) = (P j).map (C.subtype.comp L.toLinearEquiv.toLinearMap)) :
    IsHilbertSum ℂ (fun i => (Q i).comap C.subtype)
      (fun i => ((Q i).comap C.subtype).subtypeₗᵢ) := by
  let e := Equiv.ofBijective u hu
  have : ∀ j, CompleteSpace (P j) := fun j => (hc j).completeSpace_coe
  have hs' : IsHilbertSum ℂ (fun i => P (e.symm i)) (fun i => (P (e.symm i)).subtypeₗᵢ) := by
    refine IsHilbertSum.mkInternal (fun i => P (e.symm i)) ?_ ?_
    · exact fun _ _ h => hs.OrthogonalFamily (e.symm.injective.ne h)
    · exact (top_le_topologicalClosure_iSup_of_isHilbertSum P hs).trans
        (Submodule.topologicalClosure_mono (iSup_le fun j => by
          simpa using le_iSup (fun i => P (e.symm i)) (e j)))
  have heq : (fun i => (Q i).comap C.subtype) =
      (fun i => (P (e.symm i)).map L.toLinearEquiv.toLinearMap) := by
    funext i
    obtain ⟨j, rfl⟩ := e.surjective i
    rw [e.symm_apply_apply, show Q (e j) = _ from he j, Submodule.map_comp,
      Submodule.comap_map_eq_of_injective C.subtype_injective]
  let IsSum (D : I → Submodule ℂ C) := IsHilbertSum ℂ (fun i => D i) (fun i => (D i).subtypeₗᵢ)
  change IsSum (fun i => (Q i).comap C.subtype)
  rw [heq]
  exact isHilbertSum_map_linearIsometryEquiv L (fun i => P (e.symm i)) (fun i => hc _) hs'

variable (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (r : ℕ)

/-- The full rank `r + 1` linear cuspidal index at trivial split centre. -/
abbrev KPLinearIndex := {S : CuspidalOperatorRealization K r //
  CuspidalPairPoles.IsTrivialOnSplitCentre S}

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "Cusp" => canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
  parabolicDynamic hGL
local notation "L₂" => Lp ℂ 2 (canonicalMeasure K GLG)

/-- Operator multiplicity one makes the fixed-rank class a faithful index. -/
theorem kpLinearIndex_injective : Function.Injective (fun S : KPLinearIndex K r =>
    PositiveRankCuspidalClass.ofFixedRank S.val.isoClass) := by
  intro S T he
  apply Subtype.ext
  have h := cuspidalOperatorMultiplicityOne K r S.val T.val
    ((PositiveRankCuspidalClass.ofFixedRank_isoClass_eq_iff S.val T.val).mp he)
  cases S with
  | mk s hs =>
    cases T with
    | mk t ht =>
      cases s
      cases t
      cases h
      rfl

local instance cuspComplete : CompleteSpace Cusp :=
  (isClosed_canonicalFullAEL2CuspidalSubmodule K GLG centralSplitTorusCharacter
    parabolicDynamic hGL).completeSpace_coe

set_option maxHeartbeats 3200000 in
/-- The closures of all split-centre-trivial cuspidal realizations, each taken once,
form an internal Hilbert sum of the canonical cuspidal subspace. -/
theorem kpLinearClosure_hilbertSum :
    IsHilbertSum ℂ (fun S : KPLinearIndex K r =>
      (cuspidalRealizationClosure K r S.val).comap (Cusp).subtype)
      (fun S => ((cuspidalRealizationClosure K r S.val).comap (Cusp).subtype).subtypeₗᵢ) := by
  classical
  let T := canonicalTorus K GLG
  let i := canonicalComponent K GLG
  let := canonical_finiteIndex K GLG hGL
  let := normOneHaarRightInvariant K GLG (hGL).smooth (hGL).connectedSpace
  have hs := isSplitComponent_canonicalComponent K GLG
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let := Fintype.ofFinite I
  let hi := canonical_characterRestrict_injective K GLG centralSplitTorusCharacter hGL
  let hc := hs.1.2
  let C := fullAEL2CuspidalSubmodule K GLG parabolicDynamic hGL T i hi I e hc
  let π := fullAEL2CuspidalBoundedRightAction K GLG parabolicDynamic hGL T i hi I e hc
  have hn := norm_fullAEL2CuspidalBoundedRightAction K GLG parabolicDynamic hGL T i hi I e hc
  let : CompleteSpace C := (fullAEL2CuspidalClosedSubmodule K GLG parabolicDynamic hGL
    T i hi I e hc).isClosed.completeSpace_coe
  obtain ⟨A, hA, hsum, -⟩ := groupSchemeFullAEL2CuspidalDecomposition K GLG parabolicDynamic hGL
    T i hi I e hc (generalLinearFullAEL2CuspidalCompactness K (r + 1) parabolicDynamic hGL T i hi I e hc)
  let : ∀ j : A, CompleteSpace j.val := fun j => (hA _ j.property).2.1.completeSpace_coe
  have hreal (j : A) := generalLinearCuspidalSummandRealization K r parabolicDynamic T i hi I e hc
    j.val (hA _ j.property)
  choose R Φ hΦ hcl using hreal
  have ht (j : A) : CuspidalPairPoles.IsTrivialOnSplitCentre (R j) :=
    isTrivialOnSplitCentre_of_hasPositiveDescent K r (R j)
      (fun f => ⟨(hΦ j f).choose, (hΦ j f).choose_spec.1⟩)
  let u : A → KPLinearIndex K r := fun j => ⟨R j, ht j⟩
  let U := canonicalL2Equiv K GLG
  have hC : C.map (U.toLinearEquiv : _ →ₗ[ℂ] _) = Cusp := by
    ext x
    rw [Submodule.mem_map_equiv, mem_canonicalFullAEL2CuspidalSubmodule_iff K GLG]
    rfl
  let L : C ≃ₗᵢ[ℂ] Cusp := (U.submoduleMap C).trans (LinearIsometryEquiv.ofEq _ _ hC)
  have hL (x : C) : (L x : L₂) = U (x : Lp ℂ 2 _) := LinearIsometryEquiv.coe_ofEq_apply hC _
  let D := (Cusp).subtype.comp L.toLinearEquiv.toLinearMap
  have he (j : A) : cuspidalRealizationClosure K r (u j).val = j.val.map D := by
    have hj (f : (R j).Space) : IsCanonicalGeneralLinearFormClass K r (D (Φ j f))
        ((R j).realization.toContinuous f) := by
      change IsGeneralLinearFormClass K r T i (U.symm (L (Φ j f) : L₂)) _
      rw [hL, LinearIsometryEquiv.symm_apply_apply]
      exact hΦ j f
    rw [cuspidalRealizationClosure_eq_closure_range K r (R j) (D.comp (Φ j)) hj,
      LinearMap.range_comp]
    apply SetLike.coe_injective
    rw [Submodule.topologicalClosure_coe, Submodule.map_coe, Submodule.map_coe]
    let M := (Cusp).subtypeₗᵢ.comp L.toLinearIsometry
    exact (M.isometry.isClosedEmbedding.isClosedMap.closure_image_eq_of_continuous
      M.continuous _).trans (congrArg (fun Q : Submodule ℂ C => (Q.map D : Set L₂)) (hcl j))
  have hinj : Function.Injective u := by
    intro j k h
    have h' := congrArg (fun S : KPLinearIndex K r => cuspidalRealizationClosure K r S.val) h
    rw [he, he] at h'
    exact Subtype.ext (Submodule.map_injective_of_injective (f := D)
      ((Cusp).subtype_injective.comp L.injective) h')
  have hsurj : Function.Surjective u := by
    intro S
    obtain ⟨P, Ψ, hP, hΨ, hΨcl⟩ := generalLinearCuspidalRealizationSummand K r parabolicDynamic
      T i hi I e hc S.val (hasPositiveDescent_of_isTrivialOnSplitCentre K r S.val S.property)
    obtain ⟨Q, hQ, B, hB⟩ := unitarySchurHilbertSum.2 C _ π hn A
      (fun X hX => (hA X hX).2.2) hsum P hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
    let j : A := ⟨Q, hQ⟩
    have heq := generalLinearCuspidalSummandEquivalence K r parabolicDynamic T i hi I e hc
      P Q hP (hA Q hQ) hP.2.2.1 B hB S.val (R j) Ψ (Φ j) hΨ hΨcl (hΦ j) (hcl j)
    exact ⟨j, (kpLinearIndex_injective K r
      ((PositiveRankCuspidalClass.ofFixedRank_isoClass_eq_iff S.val (u j).val).mpr heq)).symm⟩
  exact transport_sum Cusp L (fun j : A => j.val) (fun j => (hA _ j.property).2.1) hsum
    (fun S : KPLinearIndex K r => cuspidalRealizationClosure K r S.val) u ⟨hinj, hsurj⟩ he

open Langlands.Analysis.OperatorIdeals

local instance (S : KPLinearIndex K r) : CompleteSpace (cuspidalRealizationClosure K r S.val) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Compress an ambient operator to one indexed cuspidal closure. -/
def kpLinearCompression (B : L₂ →L[ℂ] L₂) (S : KPLinearIndex K r) :
    cuspidalRealizationClosure K r S.val →L[ℂ] cuspidalRealizationClosure K r S.val :=
  (cuspidalRealizationClosure K r S.val).orthogonalProjectionOnto ∘L B ∘L
    (cuspidalRealizationClosure K r S.val).subtypeL

/-- Trace class is required only on the full cuspidal compression. Its trace is the
unconditional sum over the linear cuspidal index. -/
theorem kpLinearCompression_hasSum (B : L₂ →L[ℂ] L₂)
    (hB : IsTraceClass ((Cusp).orthogonalProjectionOnto ∘L B ∘L (Cusp).subtypeL)) :
    (∀ S : KPLinearIndex K r, IsTraceClass (kpLinearCompression K r B S)) ∧
      HasSum (fun S : KPLinearIndex K r => operatorTrace (kpLinearCompression K r B S))
        (operatorTrace ((Cusp).orthogonalProjectionOnto ∘L B ∘L (Cusp).subtypeL)) := by
  let Q := fun S : KPLinearIndex K r => cuspidalRealizationClosure K r S.val
  have hQ (S : KPLinearIndex K r) : Q S ≤ Cusp :=
    cuspidalRealizationClosure_le_canonicalFullAEL2CuspidalSubmodule K r S.val
      (hasPositiveDescent_of_isTrivialOnSplitCentre K r S.val S.property)
  have : ∀ S, CompleteSpace ((Q S).comap (Cusp).subtype) := fun S =>
    ((Submodule.isClosed_topologicalClosure _).preimage (Cusp).subtypeL.continuous).completeSpace_coe
  exact hilbertSum_trace_hasSum_comap Cusp Q hQ (kpLinearClosure_hilbertSum K r) B hB

end Langlands.KazhdanPatterson
