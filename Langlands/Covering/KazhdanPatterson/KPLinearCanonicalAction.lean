import Langlands.Covering.KazhdanPatterson.KPLinearHilbertHecke
import Langlands.Automorphic.CuspidalRealizationArchimedeanIsotypicProof
import Langlands.Automorphic.GeneralLinearCuspidalSummandPresentation
import Langlands.Global.AdelicGroupDiscreteSpectrumReduction
import Langlands.Representation.Archimedean.HilbertSubmoduleAction

/-! # The linear spherical trace on a canonical cuspidal closure -/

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

local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

private theorem dense_restrict {U E : Type} [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (j : U →ₗ[ℂ] E) {P : Submodule ℂ E}
    (hP : (LinearMap.range j).topologicalClosure = P) (hj : ∀ x, j x ∈ P) :
    DenseRange (j.codRestrict P hj) := by
  subst P
  exact Langlands.Archimedean.rangeClosureEmbedding_denseRange j

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "P" => cuspidalRealizationClosure K r S

/-- The canonical bounded right action restricted to the closure of the form classes. -/
def kpLinearClosureAction : AdelicGroupPoints K GLG →* (P →L[ℂ] P) :=
  IsotypicTrace.restrictAction (canonicalL2BoundedRightAction hGL) P
    (DivisionHeckeClass.isIrreducibleSubrepresentation_cuspidalRealizationClosure K r S hS).2.2.1

theorem kpLinearClosureAction_norm (a : AdelicGroupPoints K GLG) (x : P) :
    ‖kpLinearClosureAction S hS a x‖ = ‖x‖ :=
  norm_canonicalL2RightAction hGL a x.val

/-- Insertion of a local matrix in the canonical group scheme model. -/
def kpLinearPlaceMap (K : Type) [Field K] [NumberField K] (r : ℕ) (v : FinitePlace K) :
    FiniteLocalGL K (r + 1) v →* AdelicGroupPoints K
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) :=
  (ofPlace K _ (.inr v)).comp (localGLEquiv K (r + 1) (.inr v)).symm.toMonoidHom

set_option maxHeartbeats 1500000 in
/-- The class map intertwines each local restriction and has dense image in the closure. -/
theorem kpLinearClosureAction_dense :
    ∃ j : S.Space →ₗ[ℂ] P, DenseRange j ∧ ∀ v : FinitePlace K,
      TraceFormula.RestrictedTensor.IsOccurrence (kpLinearClosureAction S hS) (kpLinearPlaceMap K r v)
        (S.realization.localRepresentation v) j := by
  obtain ⟨χ, hχ, hSχ⟩ := cuspidalSplitCentreUnitaryCentralCharacter K r S hS
  let b := OperatorDeterminantSlice.unitaryForm K (r + 1) S.realization (Nat.succ_ne_zero r)
    S.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band K S)
  have hb : ComputesBandInnerProduct S.realization b :=
    OperatorDeterminantSlice.unitaryForm_inner K (r + 1) S.realization (Nat.succ_ne_zero r)
      S.cuspidal χ hχ hSχ (memLp_cuspidal_toQuotient_band K S)
  obtain ⟨j, _, hj, hlocal, _⟩ := exists_canonicalRealizationCompletion K r S χ hχ hSχ b hb
    (hasPositiveDescent_of_isTrivialOnSplitCentre K r S hS)
  have hm (x : S.Space) : j x ∈ P := by
    rw [← hj]
    exact Submodule.le_topologicalClosure _ ⟨x, rfl⟩
  refine ⟨j.codRestrict P hm, dense_restrict j hj hm, fun v g x => ?_⟩
  exact Subtype.ext (hlocal v g x)

theorem kpLinearClosureAction_separates (v : FinitePlace K) :
    TraceFormula.RestrictedTensor.OccurrencesSeparate (kpLinearClosureAction S hS) (kpLinearPlaceMap K r v)
      (S.realization.localRepresentation v) := by
  obtain ⟨j, hj, he⟩ := kpLinearClosureAction_dense S hS
  intro B B' h
  exact DFunLike.coe_injective (hj.equalizer B.continuous B'.continuous (funext (h j (he v))))

private theorem cont_local (v : FinitePlace K) (x : P) :
    Continuous fun g => kpLinearClosureAction S hS (kpLinearPlaceMap K r v g) x :=
  ((continuous_canonicalL2RightAction_orbit hGL x.val).comp
    ((continuous_ofPlace K _ (.inr v)).comp
      (localGLHomeomorph K (r + 1) (.inr v)).symm.continuous)).subtype_mk _

attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology

theorem kpLinearClosureAction_continuous (v : FinitePlace K) (x : P) :
    Continuous fun g => kpLinearClosureAction S hS (kpLinearPlaceMap K r v g) x := by
  have h := cont_local S hS v x
  let C := fun τ : TopologicalSpace (FiniteLocalGL K (r + 1) v) =>
    @Continuous _ _ τ _ (fun g => kpLinearClosureAction S hS (kpLinearPlaceMap K r v g) x)
  exact (congrArg C (FiniteAdelicGL.localGL_topology_eq K v (r + 1))).mp h

/-- The canonical cuspidal closure carries the induced complete space structure. -/
local instance closureComplete : CompleteSpace P :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

local instance (v : FinitePlace K) : SecondCountableTopology (FiniteLocalGL K (r + 1) v) :=
  (padicField v).canonicalTopologicalData.generalLinearSecondCountableTopology (r + 1)

local instance (v : FinitePlace K) : (sphericalHaar (padicField v) r).IsHaarMeasure :=
  sphericalHaar_isHaar (padicField v) r

variable {V : Finset (FinitePlace K)}

/-- Integrate a spherical test on the canonical cuspidal closure. -/
def kpLinearClosureHecke (v : FinitePlace K) (f : SphericalHeckeAlgebra (padicField v) r) :
    P →L[ℂ] P :=
  TraceFormula.RestrictedTensor.heckeOperator (sphericalHaar (padicField v) r)
    (kpLinearClosureAction S hS) (kpLinearPlaceMap K r v) (kpLinearClosureAction_norm S hS)
    (kpLinearClosureAction_continuous S hS v)
    (Hecke.HeckeAlgebra.toTestFunction _ (Hecke.HeckeAlgebra.Corner.toHeckeAlgebra
      (sphericalHaar (padicField v) r) (sphericalOpenSubgroup (padicField v) r)
      (sphericalOpenSubgroup_isCompact (padicField v) r) f))

variable (T : cuspidalRealizationClosure K r S →L[ℂ] cuspidalRealizationClosure K r S)
  (hT : ∀ v ∉ V, ∀ x, ∀ g ∈ sphericalSubgroup (padicField v) r,
    kpLinearClosureAction S hS (kpLinearPlaceMap K r v g) (T x) = T x)

include hT

local notation "ι₀" => fun w : {v // v ∉ V} => kpLinearPlaceMap K r (Subtype.val w)
local notation "hc₀" => fun w : {v // v ∉ V} => kpLinearClosureAction_continuous S hS (Subtype.val w)

/-- A nonzero operator with fixed range on the canonical closure forces outside support. -/
theorem kpLinearSupport_of_closure (hne : T ≠ 0) :
    KPLinearSupport r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) :=
  kpLinearSupport_of_hilbert (kpLinearClosureAction S hS) (kpLinearClosureAction_norm S hS)
    ι₀ hc₀ S hS (fun w => kpLinearClosureAction_separates S hS w.val) T
    (fun w => kpLinearHilbertHecke_one_mul _ _ _ _ T w (hT w.val w.property)) hne

set_option maxHeartbeats 1500000 in
/-- The trace on the canonical cuspidal closure has the required product of outside weights. -/
theorem kpLinearClosureHecke_trace (R : Finset {v // v ∉ V})
    (f : ∀ w : {v // v ∉ V}, SphericalHeckeAlgebra (padicField w.val) r) :
    operatorTrace ((R.toList.map (fun w : {v // v ∉ V} =>
      kpLinearClosureHecke S hS w.val (f w))).prod * T) =
      operatorTrace T * ∏ w ∈ R, kpSatakeEvaluation (padicField w.val)
        (kpLinearParameters r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) w) (f w) :=
  kpLinearHilbertHecke_trace (kpLinearClosureAction S hS) (kpLinearClosureAction_norm S hS)
    ι₀ hc₀ S hS (fun w => kpLinearClosureAction_separates S hS w.val) T
    (fun w => kpLinearHilbertHecke_one_mul _ _ _ _ T w (hT w.val w.property)) R f

end Langlands.KazhdanPatterson
