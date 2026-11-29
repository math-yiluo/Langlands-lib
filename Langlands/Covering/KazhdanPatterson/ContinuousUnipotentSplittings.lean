import Langlands.Covering.KazhdanPatterson.BlockUnipotentLifts
import Langlands.Covering.KazhdanPatterson.SplittingGerms
import Langlands.Group.GL.UpperUnipotentPowers

/-! # Continuous splittings over standard unipotent radicals -/

namespace Langlands.KazhdanPatterson

open Filter Topology
open scoped Topology

section Splittings

variable {E G H : Type*} [Group E] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
  {π : E →* G} {e : ℕ}

/-- A homomorphic lift from a group with the local power-map property is continuous
in the topology coming from an open splitting. -/
theorem LocalSplitData.continuous_lift_of_powerMapOpenAtOne (D : LocalSplitData π)
    (he : PowerMapOpenAtOne H e) (hc : π.ker ≤ Subgroup.center E)
    (hk : ∀ z ∈ π.ker, z ^ e = 1) (j : H →* G) (hj : Continuous j)
    (s : H →* E) (hs : ∀ u, π (s u) = j u) : @Continuous H E _ D.topology s := by
  let : TopologicalSpace E := D.topology
  let : IsTopologicalGroup E := D.isTopologicalGroup
  let K : OpenSubgroup H := D.base.comap j hj
  let i : K →* H := K.toSubgroup.subtype
  let f : K →* D.base := (j.comp i).codRestrict D.base.toSubgroup fun u => u.property
  have hp : π.comp (s.comp i) = π.comp (D.lift.comp f) := by
    ext u
    exact (hs u.val).trans (D.projects (f u)).symm
  have heq := eventually_eq_lifts_of_powerMapOpenAtOne (he.openSubgroup K) hc hk _ _ hp
  have hf : Continuous f := (hj.comp continuous_subtype_val).subtype_mk _
  have hD : Continuous (D.lift.comp f) := D.isOpenEmbedding_lift.continuous.comp hf
  apply continuous_of_continuousAt_one s
  have hK : Filter.map i (𝓝 (1 : K)) = 𝓝 (1 : H) :=
    K.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq 1
  change Filter.map s (𝓝 1) ≤ 𝓝 (s 1)
  rw [← hK, Filter.map_map, map_one]
  change Filter.map (s.comp i) (𝓝 1) ≤ 𝓝 1
  rw [Filter.map_congr heq]
  simpa only [ContinuousAt, Filter.Tendsto, map_one] using
    (hD.continuousAt : ContinuousAt (D.lift.comp f) 1)

end Splittings

section MatrixRoots

open GeneralLinear (upperUnipotent upperUnipotentPowerEquiv upperUnipotentPowerRootContinuous)

variable {r : ℕ} {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  (e : ℕ) (he : (e : F) ≠ 0)

/-- The power bijection of the standard upper-unipotent group is a homeomorphism. -/
noncomputable def upperUnipotentPowerHomeomorph : upperUnipotent r F ≃ₜ upperUnipotent r F where
  toEquiv := upperUnipotentPowerEquiv e he
  continuous_toFun := continuous_pow e
  continuous_invFun := (upperUnipotentPowerRootContinuous e).continuous

/-- The power bijection of a standard block radical is a homeomorphism. -/
noncomputable def blockUnipotentPowerHomeomorph (B : GeneralLinear.BlockShape r) :
    B.unipotentSubgroup F ≃ₜ B.unipotentSubgroup F where
  toEquiv := B.unipotentSubgroupPowerEquiv e he
  continuous_toFun := continuous_pow e
  continuous_invFun := by
    let i (a : B.unipotentSubgroup F) : upperUnipotent r F :=
      ⟨a.val, B.unipotentSubgroup_le_upperUnipotent a.property⟩
    have hi : Continuous i := continuous_subtype_val.subtype_mk _
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp ((upperUnipotentPowerRootContinuous e).continuous.comp hi)

include he in
theorem powerMapOpenAtOne_upperUnipotent : PowerMapOpenAtOne (upperUnipotent r F) e := by
  have h := (upperUnipotentPowerHomeomorph (r := r) e he).map_nhds_eq (1 : upperUnipotent r F)
  change Filter.map (fun x : upperUnipotent r F => x ^ e) (𝓝 1) = 𝓝 ((1 : upperUnipotent r F) ^ e) at h
  simpa only [PowerMapOpenAtOne, one_pow] using h

include he in
theorem powerMapOpenAtOne_blockUnipotent (B : GeneralLinear.BlockShape r) :
    PowerMapOpenAtOne (B.unipotentSubgroup F) e := by
  have h := (blockUnipotentPowerHomeomorph e he B).map_nhds_eq (1 : B.unipotentSubgroup F)
  change Filter.map (fun x : B.unipotentSubgroup F => x ^ e) (𝓝 1) = 𝓝 ((1 : B.unipotentSubgroup F) ^ e) at h
  simpa only [PowerMapOpenAtOne, one_pow] using h

variable {E : Type*} [Group E] {π : E →* GeneralLinear r F} (D : LocalSplitData π)
  (hπ : Function.Surjective π) (hc : π.ker ≤ Subgroup.center E) (hk : ∀ z ∈ π.ker, z ^ e = 1)

/-- The unique upper-unipotent splitting is continuous in the local splitting topology. -/
theorem continuous_glUpperUnipotentSplitting :
    @Continuous (upperUnipotent r F) E _ D.topology
      (glUpperUnipotentSplitting e he π hπ hc hk).default.val :=
  D.continuous_lift_of_powerMapOpenAtOne (powerMapOpenAtOne_upperUnipotent e he) hc hk
    (upperUnipotent r F).subtype continuous_subtype_val _
    (glUpperUnipotentSplitting e he π hπ hc hk).default.property

/-- The unique standard block-radical splitting is continuous in the local splitting topology. -/
theorem continuous_blockUnipotentSplitting (B : GeneralLinear.BlockShape r) :
    @Continuous (B.unipotentSubgroup F) E _ D.topology
      (blockUnipotentSplitting B e he π hπ hc hk).default.val :=
  D.continuous_lift_of_powerMapOpenAtOne (powerMapOpenAtOne_blockUnipotent e he B) hc hk
    (B.unipotentSubgroup F).subtype continuous_subtype_val _
    (blockUnipotentSplitting B e he π hπ hc hk).default.property

end MatrixRoots

end Langlands.KazhdanPatterson
