import Langlands.Covering.KazhdanPatterson.KPFixedTypeFibre
import Langlands.Covering.KazhdanPatterson.KPLinearFactorTransport
import Langlands.Covering.KazhdanPatterson.KPLinearFixedSupport
import Langlands.Covering.KazhdanPatterson.KPIrreducibleCellProjection

/-! # Linear cuspidal indices at a fixed type and finite levels -/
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

local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p

open OperatorDeterminantSlice
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
attribute [local instance] kpLinearFactorsCuspidalComplete
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open ArchimedeanUnitary Langlands.BaseChange

variable (S : KPLinearIndex K r) (v : Global.FinitePlace K)

private local instance {m : ℕ} {p : Global.FinitePlace K} (T : LocalRealization K m p) :
    AddCommGroup T.Space := Submodule.addCommGroup _
private local instance {p : Global.FinitePlace K} (m : ℕ) : TopologicalSpace (FiniteLocalGL K m p) :=
  (padicField p).canonicalGeneralLinearTopology m


private theorem exists_local_object :
    ∃ A : AutomorphicObject.{0,0} (padicField v) r.succPNat,
      IsCuspidalRealizationLocalComponent S.val v A.obj.representation := by
  obtain ⟨B, hI, hA⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence K r S.val
  obtain ⟨P, hP⟩ := S.val.exists_presentation_of_finiteSlice B hI hA
  let T := P.localComponent v
  let i := S.val.realization.localSubspaceInclusion v T (P.localComponent_le_full v)
  refine ⟨T.padicObject (hP v).1 (hP v).2, ⟨i, fun hi => ?_⟩, P.localComponent_isotypicPart_eq_top v⟩
  have : T.representation.IsIrreducible := (hP v).1
  have : Nontrivial T.Space := CuspidalSupport.nontrivial_of_isIrreducible T.representation
  obtain ⟨x, hx⟩ := exists_ne (0 : T.Space)
  apply hx
  apply S.val.realization.localSubspaceInclusion_injective v T (P.localComponent_le_full v)
  change i.toLinearMap x = i.toLinearMap 0
  rw [hi]
  rfl

/-- An ordinary competitor at any finite place of the linear realization. -/
def kpLinearLocalObject : AutomorphicObject.{0,0} (padicField v) r.succPNat :=
  (exists_local_object S v).choose

theorem kpLinearLocalObject_component :
    IsCuspidalRealizationLocalComponent S.val v (kpLinearLocalObject S v).obj.representation :=
  (exists_local_object S v).choose_spec

set_option hygiene false in
local notation "L" => fun p : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K p).Completion
local notation "M" => fun p : Global.FinitePlace K => GeneralLinear (r + 1) (L p)

local instance (p : Global.FinitePlace K) : MeasurableSpace (M p) := borel _
local instance (p : Global.FinitePlace K) : BorelSpace (M p) := ⟨rfl⟩
local instance (p : Global.FinitePlace K) : T2Space (M p) := LocalFieldTopology.generalLinear_t2Space _ _
local instance (p : Global.FinitePlace K) : LocallyCompactSpace (M p) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace _ _
local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (M p) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _

variable (u : ∀ p : Global.FinitePlace K, FiniteCompletion K p ≃+* (HeightOneSpectrum.adicAbv K p).Completion)
  (hu : ∀ p, Continuous (u p) ∧ Continuous (u p).symm) (V : Finset (Global.FinitePlace K))

omit [CompactSpace (AdeleQuotient K)] in
include hu in
theorem kpLinearPadicContinuous : @Continuous _ _ (padicField v).canonicalTopologicalData.topology
    (inferInstanceAs (TopologicalSpace (L v))) (u v) := by
  rw [← completion_topology_eq v]
  exact (hu v).1

omit [CompactSpace (AdeleQuotient K)] in
include hu in
theorem kpLinearPadicContinuous_symm : @Continuous _ _ (inferInstanceAs (TopologicalSpace (L v)))
    (padicField v).canonicalTopologicalData.topology (u v).symm := by
  rw [← completion_topology_eq v]
  exact (hu v).2

/-- The chosen component in the matrix coordinates of a completion test. -/
def kpLinearModel := kpCellOrdinaryModel (padicField v) (kpLinearLocalObject S v) (u v)
  (kpLinearPadicContinuous v u hu) (kpLinearPadicContinuous_symm v u hu)

theorem kpLinearModel_admissible : IsAdmissible (kpLinearModel S v u hu) :=
  kpCellOrdinaryModel_admissible _ _ _ _ _

theorem kpLinearModel_irreducible : Representation.IsIrreducible (kpLinearModel S v u hu) := by
  let : TopologicalSpace (FiniteCompletion K v) := (padicField v).canonicalTopologicalData.topology
  exact (isIrreducible_comp_continuousMulEquiv_iff _ (GeneralLinear.fieldEquiv (r+1) (u v).symm
    (kpLinearPadicContinuous_symm v u hu) (kpLinearPadicContinuous v u hu))).mpr
      (kpLinearLocalObject S v).property.1

theorem kpLinearModel_component : IsCuspidalRealizationLocalComponent S.val v
    ((kpLinearModel S v u hu).comp (Matrix.GeneralLinearGroup.map (u v).toRingHom)) := by
  have he : (kpLinearModel S v u hu).comp (Matrix.GeneralLinearGroup.map (u v).toRingHom) =
      (kpLinearLocalObject S v).obj.representation := by
    apply MonoidHom.ext
    intro x
    apply congrArg (kpLinearLocalObject S v).obj.representation
    change Matrix.GeneralLinearGroup.map (n := Fin (r+1)) (u v).symm.toRingHom
      (Matrix.GeneralLinearGroup.map (u v).toRingHom x) = x
    ext i j
    simp
  rw [he]
  exact kpLinearLocalObject_component S v

local instance : MeasurableSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace K (r + 1)
local instance : BorelSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K (r + 1)
local instance (p : Global.FinitePlace K) : (kpLinearCompletionHaar u hu r p).IsHaarMeasure :=
  (kpLinearCompletionChart p (u p) (hu p).1 (hu p).2 r).isHaarMeasure_map (localHaar K r p)

variable (d : KPLinearIndex K r → ℝ) (t : ℝ)

/-- Product prescription using one choice of local objects for all levels and tests. -/
theorem kpLinearRestrictedWeight_model (g : SmoothCompactKernel K (r + 1))
    (f : ∀ p : V, SchwartzBruhat (M p.val)) (hs : KPLinearSupport r V (kpLinearClass S))
    (ht : d S = t) :
    kpLinearRestrictedWeight V g (kpLinearCompletionTests u hu V f) d t (kpLinearClass S) =
      (∏ p : V, Character.distribution (kpLinearCompletionHaar u hu r p.val)
        (kpLinearModel S p.val u hu) (kpLinearModel_admissible S p.val u hu) (f p)) *
          operatorTrace (kpLinearInfiniteOperator S g) := by
  obtain ⟨T, he, _, s, hV, hT⟩ := hs
  rw [PositiveRankCuspidalClass.ofFixedRank_injective r he] at hT
  rw [kpLinearRestrictedWeight_completion S u hu V g f d t hT hV _
    (fun p => kpLinearModel S p.val u hu) (fun p => kpLinearModel_admissible S p.val u hu)
    (fun p => kpLinearModel_irreducible S p.val u hu) (fun p => kpLinearModel_component S p.val u hu),
    ite_eq_left ht]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (π : InfiniteAdelicGL K (r+1) →* (H →L[ℂ] H))

/-- The split-centre-trivial cuspidal indices with prescribed label, archimedean
representation, level inside `V` and spherical support outside `V`. -/
def kpLinearFixedType (J : ∀ p : V, OpenSubgroup (M p.val)) : Set (KPLinearIndex K r) :=
  {T | KPLinearSupport r V (kpLinearClass T) ∧ d T = t ∧
    UnitarilyEquivalent (kpLinearInfiniteRepresentation T) π ∧
    ∀ p : V, Nontrivial (fixedVectors (kpLinearModel T p.val u hu) (J p).toSubgroup)}

theorem finite_kpLinearFixedType (J : ∀ p : V, OpenSubgroup (M p.val))
    (hi : IsIrreducibleUnitaryRepresentation π)
    (hJ : ∀ p : V, IsCompact (J p : Set (M p.val))) :
    (kpLinearFixedType u hu V d t π J).Finite := by
  let W := fun (T : KPLinearIndex K r) (f : ∀ p : V, SchwartzBruhat (M p.val))
    (g : SmoothCompactKernel K (r+1)) =>
    kpLinearRestrictedWeight V g (kpLinearCompletionTests u hu V f) d t (kpLinearClass T)
  have hw (f g) : Summable (fun T => W T f g) :=
    (kpLinearRestrictedWeight_summable V g (kpLinearCompletionTests u hu V f) d t).comp_injective
      (kpLinearIndex_injective K r)
  apply (finite_kpFixedTypeTerm (G := fun p : V => M p.val) (leftHaarMeasure K (r+1)) π
    (fun p : V => kpLinearCompletionHaar u hu r p.val) J hi hJ W hw).subset
  rintro T ⟨hs, ht, he, hfix⟩
  exact ⟨_, _, _, _, kpLinearInfiniteRepresentation T, kpLinearInfiniteOperator T,
    kpLinearInfiniteRepresentation_irreducible T, kpLinearInfiniteOperator_integrated T, he,
    _, _, _, fun p => kpLinearModel T p.val u hu, fun p => kpLinearModel_admissible T p.val u hu,
    hfix, fun f g => kpLinearRestrictedWeight_model T u hu V d t g f hs ht⟩

/-- At a single place, project the global set of competitors into the ordinary
category used by the cell projection. -/
theorem finite_kpLinearLocalObject_image (J : ∀ p : V, OpenSubgroup (M p.val))
    (hi : IsIrreducibleUnitaryRepresentation π) (hJ : ∀ p : V, IsCompact (J p : Set (M p.val))) :
    ((fun T => kpLinearLocalObject T v) '' kpLinearFixedType u hu V d t π J).Finite :=
  (finite_kpLinearFixedType u hu V d t π J hi hJ).image _

end Langlands.KazhdanPatterson
