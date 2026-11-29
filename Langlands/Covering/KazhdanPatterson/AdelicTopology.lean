import Langlands.Covering.KazhdanPatterson.AdelicCocycle
import Langlands.GroupTheory.RestrictedProductCoverProjection
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # The quotient topology on the adelic cover -/

namespace Langlands.KazhdanPatterson.RestrictedProductCocycleData

noncomputable section

open Filter Function Set Topology
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
  {K : ∀ i, Subgroup (G i)} {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData K A)

private theorem projection_mapsTo_liftedLevel (i : ι) :
    MapsTo (projection (D.localCocycle i)) (D.liftedLevel i) (K i) :=
  fun x hx => ((D.mem_liftedLevel_iff i x).mp hx).2

private theorem projection_injOn_liftedLevel (i : ι) :
    InjOn (projection (D.localCocycle i)) (D.liftedLevel i) := by
  intro x hx y hy hp
  apply NormalizedTwoCocycle.Extension.ext _ hp
  exact ((D.mem_liftedLevel_iff i x).mp hx).1.trans ((D.mem_liftedLevel_iff i y).mp hy).1.symm

private theorem projection_image_liftedLevel (i : ι) :
    projection (D.localCocycle i) '' (D.liftedLevel i : Set (D.localCocycle i).Extension) = K i := by
  apply subset_antisymm (D.projection_mapsTo_liftedLevel i).image_subset
  intro g hg
  exact ⟨sectionMap (D.localCocycle i) g, (D.mem_liftedLevel_iff i _).mpr ⟨rfl, hg⟩, rfl⟩

variable [∀ i, TopologicalSpace (D.localCocycle i).Extension]

variable [∀ i, TopologicalSpace (G i)] in
/-- The componentwise projection of the restricted local covers is a local homeomorphism. -/
theorem baseCoordinates_isLocalHomeomorph
    (hπ : ∀ i, IsLocalHomeomorph (projection (D.localCocycle i)))
    (hOpen : ∀ᶠ i in cofinite, IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension)) :
    IsLocalHomeomorph D.baseCoordinates :=
  RestrictedProduct.map_isLocalHomeomorph (fun i => projection (D.localCocycle i)) hπ
    (Eventually.of_forall (D.projection_mapsTo_liftedLevel))
    (hOpen.mono fun i hi => ⟨hi, D.projection_injOn_liftedLevel i, D.projection_image_liftedLevel i⟩)

variable [Nonempty ι]

/-- Transport the topology of the central quotient to the adelic cocycle extension. -/
@[instance_reducible]
noncomputable def adelicTopology : TopologicalSpace D.cocycle.Extension :=
  .induced D.quotientCoverEquiv.symm (inferInstance : TopologicalSpace (D.RestrictedLocalCovers ⧸ D.coverMap.ker))

local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

/-- The quotient by central families of product one, as a homeomorphism. -/
noncomputable def quotientCoverHomeomorph :
    (D.RestrictedLocalCovers ⧸ D.coverMap.ker) ≃ₜ D.cocycle.Extension :=
  (D.quotientCoverEquiv.symm.toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩).symm

variable [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]
  (hOpen : ∀ᶠ i in cofinite, IsOpen (D.liftedLevel i : Set (D.localCocycle i).Extension))

include hOpen in
theorem adelic_isTopologicalGroup : IsTopologicalGroup D.cocycle.Extension := by
  let : IsTopologicalGroup D.RestrictedLocalCovers :=
    RestrictedProduct.isTopologicalGroup_of_eventually_open D.liftedLevel hOpen
  exact (D.quotientCoverHomeomorph).symm.isInducing.isTopologicalGroup D.quotientCoverEquiv.symm

include hOpen in
theorem coverMap_isOpenQuotientMap : IsOpenQuotientMap D.coverMap := by
  let : IsTopologicalGroup D.RestrictedLocalCovers :=
    RestrictedProduct.isTopologicalGroup_of_eventually_open D.liftedLevel hOpen
  exact D.quotientCoverHomeomorph.isOpenQuotientMap.comp QuotientGroup.isOpenQuotientMap_mk

variable [∀ i, TopologicalSpace (G i)] in
include hOpen in
/-- The projection of the adelic cover is a local homeomorphism in the quotient topology. -/
theorem adelicProjection_isLocalHomeomorph
    (hπ : ∀ i, IsLocalHomeomorph (projection (D.localCocycle i))) :
    IsLocalHomeomorph (projection D.cocycle) := by
  let q := D.coverMap
  let p := projection D.cocycle
  have hq : IsOpenQuotientMap q := D.coverMap_isOpenQuotientMap hOpen
  have hpq : IsLocalHomeomorph (p ∘ q) := D.baseCoordinates_isLocalHomeomorph hπ hOpen
  have hp : Continuous p := hq.continuous_comp_iff.mp hpq.continuous
  have hpOpen : IsOpenMap p := by
    intro V hV
    have he : p '' V = (p ∘ q) '' (q ⁻¹' V) := by
      rw [Set.image_comp, Set.image_preimage_eq V hq.surjective]
    rw [he]
    exact hpq.isOpenMap _ (hV.preimage hq.continuous)
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro y
  obtain ⟨x, rfl⟩ := hq.surjective y
  obtain ⟨chart, hx, hchart⟩ := hpq x
  let V := q '' chart.source
  have hV : IsOpen V := hq.isOpenMap _ chart.open_source
  refine ⟨V, hV.mem_nhds (Set.mem_image_of_mem q hx), ?_⟩
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hp.comp continuous_subtype_val)
    (Set.injOn_iff_injective.mp ?_) (hpOpen.comp hV.isOpenMap_subtype_val)
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
  apply congrArg q
  apply chart.injOn hu hv
  rw [← hchart]
  exact huv

include hOpen in
theorem adelic_locallyCompactSpace [∀ i, LocallyCompactSpace (D.localCocycle i).Extension]
    (hCompact : ∀ᶠ i in cofinite, IsCompact (D.liftedLevel i : Set (D.localCocycle i).Extension)) :
    LocallyCompactSpace D.cocycle.Extension := by
  let : IsTopologicalGroup D.RestrictedLocalCovers :=
    RestrictedProduct.isTopologicalGroup_of_eventually_open D.liftedLevel hOpen
  let : LocallyCompactSpace D.RestrictedLocalCovers :=
    RestrictedProduct.locallyCompactSpace_of_eventually_compact_open D.liftedLevel (hOpen.and hCompact)
  exact D.quotientCoverHomeomorph.locallyCompactSpace_iff.mp inferInstance

variable [∀ i, TopologicalSpace (G i)] in
include hOpen in
theorem adelic_t2Space [∀ i, T2Space (D.localCocycle i).Extension]
    (hπ : ∀ i, IsLocalHomeomorph (projection (D.localCocycle i))) :
    T2Space D.cocycle.Extension := by
  let : IsTopologicalGroup D.RestrictedLocalCovers :=
    RestrictedProduct.isTopologicalGroup_of_eventually_open D.liftedLevel hOpen
  have hb (x : D.RestrictedLocalCovers) (hx : x ∈ D.coverMap.ker) : D.baseCoordinates x = 1 := by
    change projection D.cocycle (D.coverMap x) = 1
    rw [MonoidHom.mem_ker.mp hx, map_one]
  have hImage : Set.Subsingleton (D.baseCoordinates '' (D.coverMap.ker : Set D.RestrictedLocalCovers)) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hb x hx).trans (hb y hy).symm
  let : Subsingleton (D.baseCoordinates '' (D.coverMap.ker : Set D.RestrictedLocalCovers)) :=
    hImage.coe_sort
  let : DiscreteTopology D.coverMap.ker :=
    (D.baseCoordinates_isLocalHomeomorph hπ hOpen).isLocalHomeomorphOn.discreteTopology_of_image
  let : IsClosed (D.coverMap.ker : Set D.RestrictedLocalCovers) :=
    Subgroup.isClosed_of_discreteTopology
  exact D.quotientCoverHomeomorph.symm.isEmbedding.t2Space

include hOpen in
/-- The inclusion of a single local cover into the adelic cover is continuous. -/
theorem continuous_localEmbedding [DecidableEq ι] (i : ι) : Continuous (D.localEmbedding i) := by
  let T : Set ι := {i}ᶜ
  have hT : cofinite ≤ 𝓟 T := le_principal_iff.mpr (eventually_cofinite_ne i)
  let f (x : (D.localCocycle i).Extension) :
      Πʳ j, [(D.localCocycle j).Extension, D.liftedLevel j]_[𝓟 T] :=
    ⟨Pi.mulSingle i x, eventually_principal.mpr fun j hj => by
      rw [Pi.mulSingle_eq_of_ne (show j ≠ i from hj)]
      exact (D.liftedLevel j).one_mem⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr <| continuous_pi fun j => by
    change Continuous (fun x : (D.localCocycle i).Extension =>
      Pi.mulSingle (M := fun j => (D.localCocycle j).Extension) i x j)
    by_cases hj : j = i
    · subst j
      simp only [Pi.mulSingle_eq_same]
      exact continuous_id
    · simpa only [Pi.mulSingle_eq_of_ne hj] using
        (continuous_const : Continuous (fun _ : (D.localCocycle i).Extension => (1 : (D.localCocycle j).Extension)))
  exact (D.coverMap_isOpenQuotientMap hOpen).continuous.comp ((RestrictedProduct.continuous_inclusion hT).comp hf)

end

end Langlands.KazhdanPatterson.RestrictedProductCocycleData
