import Langlands.Covering.KazhdanPatterson.KPTraceTensorCharacters
import Langlands.Covering.KazhdanPatterson.KPTraceAdelicOrbit
import Langlands.Global.AdelicGLTopology

/-! # Topology of the groups used in the adelic tensor formulas -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson

open Global KTheory GroupScheme Filter Set _root_.Topology
open NormalizedTwoCocycle.Extension (projection projection_surjective range_inl_eq_ker_projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction

/-- A finite central extension with locally homeomorphic projection inherits the
three topological properties used for the central measure comparison. -/
theorem kpTrace_local_cover_topology {Y A : Type*} [Group Y] [CommGroup A] [Finite A]
    (σ : CentralTwoCocycle Y A) [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
    (hp : IsLocalHomeomorph (projection σ)) :
    T2Space σ.Extension ∧ LocallyCompactSpace σ.Extension ∧ SecondCountableTopology σ.Extension := by
  have ht := t2Space_of_group_local_homeomorph hp
  have h : IsProperMap (projection σ) := by
    apply Global.isProperMap_groupHom_of_finiteKernel hp.continuous hp.isOpenMap (projection_surjective σ)
    rw [← range_inl_eq_ker_projection]
    exact Set.finite_range _
  have : WeaklyLocallyCompactSpace σ.Extension := by
    constructor
    intro x
    obtain ⟨K,hK,hx⟩ := exists_compact_mem_nhds (projection σ x)
    exact ⟨_,h.isCompact_preimage hK,hp.continuous.continuousAt hx⟩
  refine ⟨ht,inferInstance,?_⟩
  have : SigmaCompactSpace σ.Extension :=
    ⟨⟨fun n => projection σ ⁻¹' compactCovering Y n,
      fun n => h.isCompact_preimage (isCompact_compactCovering Y n),
      by rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]⟩⟩
  choose e he _ using hp
  obtain ⟨I,hI,hcov⟩ := isLindelof_univ.elim_countable_subcover
    (fun x => (e x).source) (fun x => (e x).open_source)
    (fun x _ => mem_iUnion.mpr ⟨x,he x⟩)
  have : Countable I := hI.to_subtype
  have : ∀ i : I, SecondCountableTopology (e i.val).source :=
    fun i => (e i.val).toHomeomorphSourceTarget.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun i : I => (e i.val).source) (fun i => (e i.val).open_source) ?_
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov (mem_univ x))
  obtain ⟨hiI,hx⟩ := mem_iUnion.mp hi
  exact mem_iUnion.mpr ⟨⟨i,hiI⟩,hx⟩

variable (K : Type) [Field K] [NumberField K] (r : ℕ)
local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => AdelicGL K r
local notation "H" => AdelicGL.determinantNormOne K r
local notation "L" => fun v => GeneralLinear r (KTheory.placeCompletion K v)

open private closed_local from Langlands.Covering.KazhdanPatterson.KPTraceAdelicOrbit
open _root_.AlgebraicGeometry AdelicBlockDeterminantCharacter
open scoped CategoryTheory.MonObj
private abbrev TraceGL := GroupScheme.GeneralLinear.groupScheme (Fin r) (CommRingCat.of K)
private local instance : IsAffine (TraceGL K r).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme _ _
private local instance : Smooth (TraceGL K r).X.hom := GroupScheme.GeneralLinear.smoothStatement _ _

theorem kpTrace_adelic_topology :
    T2Space G ∧ LocallyCompactSpace G ∧ SecondCountableTopology G ∧ LocallyCompactSpace H := by
  have ht : T2Space G :=
    (GeneralLinearGroupPoints.adelicHomeomorph K r).symm.toHomeomorph.isEmbedding.t2Space
  have hs : SecondCountableTopology G :=
    (GeneralLinearGroupPoints.adelicHomeomorph K r).symm.toHomeomorph.secondCountableTopology
  have hc : IsClosed (H : Set G) := isClosed_singleton.preimage (determinantNorm K r).continuous
  exact ⟨ht,inferInstance,hs,hc.locallyCompactSpace⟩

theorem kpTrace_place_topology (w : V) :
    T2Space ((L) w) ∧ LocallyCompactSpace ((L) w) ∧ SecondCountableTopology ((L) w) := by
  obtain ⟨ht,hl,hs,_⟩ := kpTrace_adelic_topology K r
  let v : Fin 1 ↪ V := ⟨fun _ => w,fun _ _ _ => Subsingleton.elim _ _⟩
  have h := closed_local (r := r) v 0
  exact ⟨h.isEmbedding.t2Space,h.locallyCompactSpace,h.isEmbedding.secondCountableTopology⟩

namespace KPTraceCoverData

variable {K r} {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ r c)
set_option quotPrecheck false
local notation "D" => C.datum
local notation "B" => fun v => ((D).localCocycle v).Extension
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D

/-- The topological hypotheses on groups in the two adelic tensor formulas. -/
def TensorTopology : Prop :=
  letI := C.topology
  letI := (D).adelicTopology
  (∀ v : V, T2Space ((L) v)) ∧ (∀ v : V, SecondCountableTopology ((L) v)) ∧
  (∀ v : V, LocallyCompactSpace ((L) v)) ∧
  (∀ v : V, T2Space ((B) v)) ∧ (∀ v : V, SecondCountableTopology ((B) v)) ∧
  (∀ v : V, LocallyCompactSpace ((B) v)) ∧
  T2Space G ∧ SecondCountableTopology G ∧ LocallyCompactSpace G ∧ LocallyCompactSpace H ∧
  T2Space E ∧ LocallyCompactSpace E ∧ SecondCountableTopology E ∧
  T2Space M ∧ LocallyCompactSpace M ∧ SecondCountableTopology M

open AdelicGroupPoints
private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

theorem tensorTopology (hr : r ≠ 0) : C.TensorTopology := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  have hL := kpTrace_place_topology K r
  have hB (v : V) : T2Space ((B) v) ∧ LocallyCompactSpace ((B) v) ∧ SecondCountableTopology ((B) v) := by
    obtain ⟨ht,hl,hs⟩ := hL v
    exact kpTrace_local_cover_topology ((D).localCocycle v) (C.proj v)
  obtain ⟨ht,hl,hs,hh⟩ := kpTrace_adelic_topology K r
  let cov := isFiniteCentralCovering_kpCoverProjection D C.levels C.proj
  let := (D).adelic_isTopologicalGroup C.levels
  obtain ⟨hsc,hlc⟩ := kpSplitCentreQuotient_countable_lc D C.levels C.proj
  exact ⟨fun v => (hL v).1,fun v => (hL v).2.2,fun v => (hL v).2.1,
    fun v => (hB v).1,fun v => (hB v).2.2,fun v => (hB v).2.1,
    ht,hs,hl,hh,cov.t2Space,cov.locallyCompactSpace,cov.secondCountableTopology,
    kpSplitCentreQuotient_t2Space D C.levels C.proj hr (fun a => Subtype.ext a.property),hlc,hsc⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
