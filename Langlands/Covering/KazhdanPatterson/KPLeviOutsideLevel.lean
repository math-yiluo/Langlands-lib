import Langlands.Covering.KazhdanPatterson.KPLeviAdelicTrace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreLevel
import Langlands.Covering.KazhdanPatterson.KPTraceUnitTests
import Langlands.Covering.KazhdanPatterson.KPTraceRestrictedTest
import Langlands.Covering.KazhdanPatterson.KPSupportedCorootCoefficient
import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationStatement
import Langlands.Representation.Smooth.Admissibility.CentralSupport
import Langlands.Representation.Compact.FiniteMean

/-! # The compact outside subgroup for the proper Levi traces -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 150000
namespace Langlands.KazhdanPatterson
open Filter Langlands.Compact
attribute [local instance] trivialCoefficientAction

namespace RestrictedProductCocycleData
variable {ι : Type*} [Nonempty ι] {G : ι → Type*} [∀ i, Group (G i)]
  {U : ∀ i, Subgroup (G i)} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData U A) [∀ i, TopologicalSpace (D.localCocycle i).Extension]

/-- The product of compact lifted levels with prescribed identity components
remains compact on descending to the adelic extension. -/
theorem isCompact_liftedLevelAway (S : Set ι)
    (hc : ∀ i ∉ S, IsCompact (D.liftedLevel i : Set (D.localCocycle i).Extension)) :
    letI := D.adelicTopology
    IsCompact (D.liftedLevelAway S : Set D.cocycle.Extension) := by
  classical
  let := D.adelicTopology
  let L : ∀ i, Set (D.localCocycle i).Extension := fun i => D.liftedLevel i
  let B : ∀ i, Set (D.localCocycle i).Extension := fun i => if i ∈ S then {1} else L i
  have hB (i) : IsCompact (B i) := by
    unfold B
    split
    · exact isCompact_singleton
    · exact hc i ‹_›
  have hL (i) : B i ⊆ L i := by
    unfold B
    split
    · exact Set.singleton_subset_iff.mpr (D.liftedLevel i).one_mem
    · exact Set.Subset.rfl
  have he : (D.levelFamiliesAway S : Set D.RestrictedLocalCovers) =
      {x | ∀ i, x i ∈ B i} := by
    ext x
    rw [SetLike.mem_coe, mem_levelFamiliesAway_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hx,hs⟩ i
      by_cases hi : i ∈ S
      · simpa only [B,hi,ite_true,Set.mem_singleton_iff] using hs i hi
      · simpa only [B,hi,ite_false,L,SetLike.mem_coe] using hx i
    · intro hx
      refine ⟨fun i => hL i (hx i),fun i hi => ?_⟩
      simpa only [B,hi,ite_true,Set.mem_singleton_iff] using hx i
  change IsCompact (D.coverMap '' (D.levelFamiliesAway S : Set D.RestrictedLocalCovers))
  rw [he]
  exact (kpTraceRestrictedTest.compact_box B hB (Eventually.of_forall hL)).image D.continuous_coverMap
end RestrictedProductCocycleData

namespace KPTraceCoverData
open Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open WeilHilbertSymbol (kpRootLevelPlaces)
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {r : ℕ}
  (C : KPTraceCoverData hζ (r+1) c) (V : Finset (Global.FinitePlace K))
local notation "E" => C.datum.cocycle.Extension

/-- The image of the product of the lifted finite levels away from `V`,
with identity components at `V` and at every infinite place. -/
def outsideLift : Subgroup E := C.datum.liftedLevelAway (kpRootLevelPlaces V)

theorem outsideLift_le_finite : C.outsideLift V ≤ kpFiniteAdelicCover C.datum := by
  intro g hg
  obtain ⟨x,hx,-,rfl⟩ := (C.datum.mem_liftedLevelAway_iff (S := kpRootLevelPlaces V)).mp hg
  exact C.datum.infinite_kpNumberFieldAdelicProjection_coverMap hx

theorem outsideLift_compact (hV : C.IsUniformOutside V) :
    letI := C.topology
    letI := C.datum.adelicTopology
    IsCompact (C.outsideLift V : Set E) := by
  let := C.topology
  apply C.datum.isCompact_liftedLevelAway (kpRootLevelPlaces V)
  rintro (v|v) hv
  · exact (C.tameLevel_compact_open v (hV ⟨v,hv⟩).1).1
  · exact (hv trivial).elim

theorem twistedEmbedding_mem_outsideLift (hV : C.IsUniformOutside V) (v : {v // v ∉ V})
    (g : (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension)
    (hg : g ∈ (C.tameSplit v.val (hV v).1).lift.range) :
    C.twistedEmbedding v.val g ∈ C.outsideLift V := by
  classical
  unfold twistedEmbedding
  rw [C.traceLocalEquiv_embedding]
  exact C.datum.localEmbedding_mem_liftedLevelAway (S := kpRootLevelPlaces V)
    (i := .inl v.val) v.property ((C.traceLocalEquiv_level v.val (hV v).1 g).mpr hg)

private theorem orbit_finite {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] (ρ : Representation ℂ G Z) (x : Z)
    (L U : Subgroup G) (hu : U ≤ L) (hc : IsCompact (U : Set G))
    (hx : IsSmoothVector (ρ.comp L.subtype) x) : Finite (orbit (ρ.comp U.subtype) x) := by
  have hc' : IsCompact ((Subtype.val : L → G) ⁻¹' (U : Set G)) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hc
      (fun g hg => ⟨⟨g,hu hg⟩,rfl⟩)
  apply Set.finite_coe_iff.mpr
  refine (ZCompact.finite_orbit_image _ hx hc').subset ?_
  rintro _ ⟨g,rfl⟩
  exact ⟨⟨g.val,hu g.property⟩,g.property,rfl⟩

/-- Smoothness for the finite adelic cover gives finite outside orbits, even
though the outside subgroup need not be open. -/
theorem finite_orbit_outsideLift (hV : C.IsUniformOutside V)
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] (ρ : Representation ℂ E Z) (x : Z) :
    letI := C.topology
    letI := C.datum.adelicTopology
    IsSmoothVector (ρ.comp (kpFiniteAdelicCover C.datum).subtype) x →
      Finite (orbit (ρ.comp (C.outsideLift V).subtype) x) := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  exact orbit_finite ρ x _ _ (C.outsideLift_le_finite V) (C.outsideLift_compact V hV)

end KPTraceCoverData
end Langlands.KazhdanPatterson
