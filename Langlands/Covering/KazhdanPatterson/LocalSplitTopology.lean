import Mathlib.Topology.Algebra.FilterBasis
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.IsLocalHomeomorph

/-! # The group topology from an open local splitting -/

namespace Langlands.KazhdanPatterson

open Filter Function Set Topology
open scoped Pointwise Topology

variable {E G : Type*} [Group E] [Group G] [TopologicalSpace G]

/-- A splitting over an open subgroup whose image is preserved locally by each conjugation. -/
structure LocalSplitData (π : E →* G) where
  base : OpenSubgroup G
  lift : base →* E
  projects : ∀ u, π (lift u) = u.val
  conjugate_range : ∀ x : E, ∃ V ∈ 𝓝 (1 : base), ∀ u ∈ V, x * lift u * x⁻¹ ∈ lift.range

namespace LocalSplitData

variable {π : E →* G} (D : LocalSplitData π)

theorem lift_injective : Injective D.lift :=
  fun _ _ h => Subtype.ext ((D.projects _).symm.trans ((congrArg π h).trans (D.projects _)))

variable [IsTopologicalGroup G]

local instance : IsTopologicalGroup D.base :=
  inferInstanceAs (IsTopologicalGroup D.base.toSubgroup)

/-- Images under the splitting of neighborhoods of the identity in the base subgroup. -/
@[instance_reducible]
def filterBasis : GroupFilterBasis E where
  sets := {S | ∃ V ∈ 𝓝 (1 : D.base), S = D.lift '' V}
  nonempty := ⟨D.lift '' univ, univ, Filter.univ_mem, rfl⟩
  inter_sets := by
    rintro _ _ ⟨V, hV, rfl⟩ ⟨W, hW, rfl⟩
    refine ⟨D.lift '' (V ∩ W), ⟨V ∩ W, inter_mem hV hW, rfl⟩, ?_⟩
    rintro _ ⟨u, ⟨hu, hw⟩, rfl⟩
    exact ⟨mem_image_of_mem D.lift hu, mem_image_of_mem D.lift hw⟩
  one' := by
    rintro _ ⟨V, hV, rfl⟩
    exact ⟨1, mem_of_mem_nhds hV, D.lift.map_one⟩
  mul' := by
    rintro _ ⟨V, hV, rfl⟩
    obtain ⟨W, hW, h1, hmul⟩ := exists_open_nhds_one_mul_subset hV
    refine ⟨D.lift '' W, ⟨W, hW.mem_nhds h1, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u * v, hmul (mul_mem_mul hu hv), D.lift.map_mul u v⟩
  inv' := by
    rintro _ ⟨V, hV, rfl⟩
    let W := (fun u : D.base => u⁻¹) ⁻¹' V
    have hW : W ∈ 𝓝 (1 : D.base) := by
      apply continuous_inv.continuousAt.preimage_mem_nhds
      simpa only [inv_one] using hV
    refine ⟨D.lift '' W, ⟨W, hW, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u⁻¹, hu, D.lift.map_inv u⟩
  conj' := by
    rintro x _ ⟨V, hV, rfl⟩
    obtain ⟨W, hW, hconj⟩ := D.conjugate_range x
    let f (u : D.base) : G := π x * u.val * (π x)⁻¹
    have hf : Continuous f := (continuous_const.mul continuous_subtype_val).mul continuous_const
    have hb := D.base.isOpen.isOpenEmbedding_subtypeVal
    have hV' : (Subtype.val : D.base → G) '' V ∈ 𝓝 (1 : G) := by
      rw [← show ((1 : D.base) : G) = 1 from rfl, ← hb.map_nhds_eq]
      exact image_mem_map hV
    let U := W ∩ f ⁻¹' ((Subtype.val : D.base → G) '' V)
    have hU : U ∈ 𝓝 (1 : D.base) := by
      apply inter_mem hW
      apply hf.continuousAt.preimage_mem_nhds
      simpa [f] using hV'
    refine ⟨D.lift '' U, ⟨U, hU, rfl⟩, ?_⟩
    rintro _ ⟨u, ⟨huW, huV⟩, rfl⟩
    obtain ⟨v, hv⟩ := hconj u huW
    obtain ⟨t, ht, ht'⟩ := huV
    have hvt : v = t := by
      apply Subtype.ext
      have he := congrArg π hv
      simp only [map_mul, map_inv, D.projects] at he
      exact he.trans ht'.symm
    exact ⟨t, ht, hvt ▸ hv⟩

/-- The topology whose identity neighborhoods come from the local splitting. -/
@[instance_reducible]
def topology : TopologicalSpace E :=
  D.filterBasis.topology

theorem isTopologicalGroup : @IsTopologicalGroup E D.topology _ :=
  D.filterBasis.isTopologicalGroup

theorem nhds_one_eq_map_lift :
    @nhds E D.topology 1 = Filter.map D.lift (𝓝 (1 : D.base)) := by
  ext S
  change S ∈ @nhds E D.filterBasis.topology 1 ↔ _
  rw [D.filterBasis.nhds_one_hasBasis.mem_iff, Filter.mem_map]
  constructor
  · rintro ⟨_, ⟨V, hV, rfl⟩, hs⟩
    exact mem_of_superset hV (fun u hu => hs (mem_image_of_mem D.lift hu))
  · intro hS
    exact ⟨D.lift '' (D.lift ⁻¹' S), ⟨D.lift ⁻¹' S, hS, rfl⟩, image_preimage_subset _ _⟩

theorem map_projection_nhds_one :
    Filter.map π (@nhds E D.topology 1) = 𝓝 (1 : G) := by
  rw [D.nhds_one_eq_map_lift, Filter.map_map]
  have hp : (π : E → G) ∘ D.lift = (Subtype.val : D.base → G) := funext D.projects
  rw [hp]
  exact D.base.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq 1

theorem continuous_projection : @Continuous E G D.topology _ π := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  apply continuous_of_continuousAt_one π
  change Filter.map π (𝓝 (1 : E)) ≤ 𝓝 (π 1)
  rw [map_one, D.map_projection_nhds_one]

theorem isOpenMap_projection : @IsOpenMap E G D.topology _ π := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  exact IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr D.map_projection_nhds_one.ge

theorem isOpenEmbedding_lift : @IsOpenEmbedding D.base E _ D.topology D.lift := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ D.lift_injective ?_
  · apply continuous_of_continuousAt_one D.lift
    change Filter.map D.lift (𝓝 (1 : D.base)) ≤ 𝓝 (D.lift 1)
    rw [map_one, D.nhds_one_eq_map_lift]
  · exact IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr D.nhds_one_eq_map_lift.le

/-- Each translated copy of the lifted open subgroup is a local chart for the projection. -/
theorem isLocalHomeomorph_projection : @IsLocalHomeomorph E G D.topology _ π := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr fun x => ?_
  let V := (Homeomorph.mulLeft x) '' range D.lift
  have hV : IsOpen V := (Homeomorph.mulLeft x).isOpenMap _ D.isOpenEmbedding_lift.isOpen_range
  have hx : x ∈ V := ⟨1, ⟨1, D.lift.map_one⟩, mul_one x⟩
  refine ⟨V, hV.mem_nhds hx, IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_⟩
  · exact D.continuous_projection.comp continuous_subtype_val
  · intro y z h
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := y.property
    obtain ⟨_, ⟨v, rfl⟩, hv⟩ := z.property
    change x * D.lift u = y.val at hu
    change x * D.lift v = z.val at hv
    change π y.val = π z.val at h
    rw [← hu, ← hv, map_mul, map_mul, D.projects, D.projects] at h
    have huv : u = v := Subtype.ext (mul_left_cancel h)
    exact Subtype.ext (hu.symm.trans (huv ▸ hv))
  · exact D.isOpenMap_projection.comp hV.isOpenEmbedding_subtypeVal.isOpenMap

theorem isClopen_range_lift : @IsClopen E D.topology (range D.lift) := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  exact (⟨D.lift.range, D.isOpenEmbedding_lift.isOpen_range⟩ : OpenSubgroup E).isClopen

theorem t2Space [T2Space G] : @T2Space E D.topology := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  have hc : IsClosedEmbedding D.lift := ⟨D.isOpenEmbedding_lift.isEmbedding, D.isClopen_range_lift.1⟩
  apply IsTopologicalGroup.t2Space_iff_one_closed.mpr
  simpa only [image_singleton, map_one] using
    hc.isClosedMap {1} (isClosed_singleton : IsClosed ({1} : Set D.base))

private theorem translatedLift_isOpenEmbedding (x : E) :
    @IsOpenEmbedding D.base E _ D.topology (fun u => x * D.lift u) := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  exact (Homeomorph.mulLeft x).isOpenEmbedding.comp D.isOpenEmbedding_lift

theorem locallyCompactSpace [LocallyCompactSpace G] : @LocallyCompactSpace E D.topology := by
  let : TopologicalSpace E := D.topology
  let : LocallyCompactSpace D.base := D.base.isOpen.locallyCompactSpace
  constructor
  intro x V hV
  let f (u : D.base) := x * D.lift u
  have hf := D.translatedLift_isOpenEmbedding x
  have he : f 1 = x := by simp [f]
  have hpre : f ⁻¹' V ∈ 𝓝 (1 : D.base) := by
    apply hf.continuous.continuousAt.preimage_mem_nhds
    change V ∈ 𝓝 (f 1)
    rw [he]
    exact hV
  obtain ⟨K, hK, hKV, hc⟩ := local_compact_nhds hpre
  refine ⟨f '' K, ?_, ?_, hc.image hf.continuous⟩
  · rw [← he, ← hf.map_nhds_eq]
    exact image_mem_map hK
  · rintro _ ⟨u, hu, rfl⟩
    exact hKV hu

theorem totallyDisconnectedSpace [TotallyDisconnectedSpace G] :
    @TotallyDisconnectedSpace E D.topology := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  refine totallyDisconnectedSpace_iff_connectedComponent_subsingleton.mpr fun x => ?_
  let f (u : D.base) := x * D.lift u
  have hf := D.translatedLift_isOpenEmbedding x
  have hc : IsClopen (range f) := by
    change IsClopen (range ((Homeomorph.mulLeft x) ∘ D.lift))
    rw [range_comp]
    exact ⟨(Homeomorph.mulLeft x).isClosedMap _ D.isClopen_range_lift.1,
      (Homeomorph.mulLeft x).isOpenMap _ D.isClopen_range_lift.2⟩
  have hx : x ∈ range f := ⟨1, by simp [f]⟩
  have hd : IsTotallyDisconnected (range f) := hf.isEmbedding.isTotallyDisconnected_range.mpr
    (inferInstanceAs (TotallyDisconnectedSpace (Subtype fun u : G => u ∈ D.base)))
  exact hd _ (hc.connectedComponent_subset hx) isPreconnected_connectedComponent

end LocalSplitData

end Langlands.KazhdanPatterson
