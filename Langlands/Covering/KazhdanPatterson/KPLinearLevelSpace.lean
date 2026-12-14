import Langlands.Analysis.CompactCharacterTrace
import Langlands.Covering.KazhdanPatterson.KPLinearJointLevel
import Langlands.Covering.KazhdanPatterson.KPLinearSphericalProjection
noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open GroupSchemeFunctions DiscreteHeckeIsolation OperatorDeterminantSlice CompletionPadic
open Langlands.Unramified Langlands.Correspondence Langlands.Analysis.OperatorIdeals

attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity RestrictedTensor
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxHeartbeats 2000000
set_option quotPrecheck false
set_option Elab.async false
variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "P" => cuspidalRealizationClosure K r S

local notation "eGL" => GeneralLinearGroupPoints.adelicHomeomorph K (r + 1)

attribute [local instance] closureComplete
variable (V : Finset (Global.FinitePlace K))
  (U : ∀ v : V, OpenSubgroup (FiniteLocalGL K (r+1) v.val))

/-- The subspace satisfying the specified local levels inside the simultaneous spherical space. -/
def kpLinearLevelSpace : Submodule ℂ P where
  carrier := {x | x ∈ kpLinearSphericalSpace S hS V ∧ ∀ v : V, ∀ g ∈ U v,
    kpLinearClosureAction S hS (kpLinearPlaceMap K r v.val g) x = x}
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ _ => map_zero _⟩
  add_mem' hx hy := ⟨Submodule.add_mem _ hx.1 hy.1, fun v g hg =>
    (map_add _ _ _).trans (congrArg₂ (· + ·) (hx.2 v g hg) (hy.2 v g hg))⟩
  smul_mem' c _ hx := ⟨Submodule.smul_mem _ c hx.1, fun v g hg =>
    (map_smul _ _ _).trans (congrArg (c • ·) (hx.2 v g hg))⟩

private theorem adelic_local_fixed (x : P) (v : Global.FinitePlace K) (g : FiniteLocalGL K (r+1) v)
    (h : kpLinearClosureAction S hS (kpLinearPlaceMap K r v g) x = x) :
    kpLinearClosureAction S hS ((eGL).symm (AdelicGL.ofFinite K (r+1)
      (FiniteAdelicGL.localInclusion K (r+1) v g))) x = x :=
  (congrArg (fun a => kpLinearClosureAction S hS a x) (kpLinearPlaceMap_adelic v g).symm).trans h

set_option maxHeartbeats 5000000 in
theorem kpLinearLevelSpace_finite : FiniteDimensional ℂ (kpLinearLevelSpace S hS V U) := by
  classical
  obtain ⟨χ, hχ, hSχ⟩ := cuspidalSplitCentreUnitaryCentralCharacter K r S hS
  let b := OperatorDeterminantSlice.unitaryForm K (r + 1) S.realization (Nat.succ_ne_zero r)
    S.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band K S)
  have hb : ComputesBandInnerProduct S.realization b :=
    OperatorDeterminantSlice.unitaryForm_inner K (r + 1) S.realization (Nat.succ_ne_zero r)
      S.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band K S)
  obtain ⟨_, _, _, _, J, hj, he⟩ := exists_canonicalRealizationCompletion K r S χ hχ hSχ b hb
    (hasPositiveDescent_of_isTrivialOnSplitCentre K r S hS)
  let L := kpLinearJointLevel (r+1) V U
  let j := J.toLinearMap.codRestrict P (fun z => (Set.ext_iff.mp hj _).mp ⟨z, rfl⟩)
  have hadm := S.isJointlyAdmissible
  have hrec := OperatorRealization.UnitaryForm.jointVectorRecovery b hadm
  let W := kpJointLevelSpan b L
  let : FiniteDimensional ℂ W := kpJointLevelSpan_finite b L hadm
  let : FiniteDimensional ℂ (W.map j) := Module.Finite.map W j
  refine Submodule.finiteDimensional_of_le (S₂ := W.map j) ?_
  intro x hx
  obtain ⟨y, hy⟩ := (Set.ext_iff.mp hj x.val).mpr x.property
  refine ⟨y, mem_kpJointLevelSpan b L hrec y ?_ ?_, Subtype.ext hy⟩
  · have hloc (v : Global.FinitePlace K) (g : FiniteLocalGL K (r+1) v)
        (hg : kpLinearClosureAction S hS (kpLinearPlaceMap K r v g) x = x) :
        b.completedFiniteRepresentation (FiniteAdelicGL.localInclusion K (r+1) v g) y = y := by
      let d := FiniteAdelicGL.localInclusion K (r+1) v g
      let a := AdelicGL.ofFinite K (r+1) d
      apply J.injective
      refine (congrArg J ((adelicCompletion S χ hχ hSχ b hb).boundedCompatibility.1 d y).symm).trans
        ((he a y).trans ?_)
      exact (congrArg (canonicalL2RightAction K GLG centralSplitTorusCharacter hGL ((eGL).symm a)) hy).trans
        ((congrArg Subtype.val (adelic_local_fixed S hS x v g hg)).trans hy.symm)
    refine kpLinearJointLevel_fixed (r+1) V U b.completedFiniteRepresentation y
      (b.continuous_completedFiniteOrbit S.realization.finiteRepresentation_isSmooth y)
      (fun v g hg => hloc _ _ (hx.2 v g hg)) ?_
    intro v hv g hg
    apply hloc
    apply hx.1.2 v hv g
    exact (SetLike.ext_iff.mp (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup K v r) g).mp hg
  · intro k
    let a := AdelicGL.ofInfinite K (r+1) k.val
    apply J.injective
    refine (congrArg J ((adelicCompletion S χ hχ hSχ b hb).boundedCompatibility.2 k y).symm).trans
      ((he a y).trans ?_)
    exact (congrArg (canonicalL2RightAction K GLG centralSplitTorusCharacter hGL ((eGL).symm a)) hy).trans
      ((congrArg Subtype.val (hx.1.1 k)).trans hy.symm)

theorem kpLinearLevelSpace_traceClass (B : P →L[ℂ] P)
    (hB : ∀ x, B x ∈ kpLinearLevelSpace S hS V U) : IsTraceClass B := by
  let := kpLinearLevelSpace_finite S hS V U
  exact Langlands.Analysis.isTraceClass_of_range_le (kpLinearLevelSpace S hS V U) B hB

end Langlands.KazhdanPatterson
