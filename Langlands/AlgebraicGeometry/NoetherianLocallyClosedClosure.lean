import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Sober

/-! # Closures of locally closed subsets in Noetherian spaces -/

open TopologicalSpace

namespace Langlands.AlgebraicGeometry

/-- A point of the closure of a locally closed set has a generization in that set. -/
theorem exists_specializes_of_mem_closure_inter
    {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X]
    {U Z : Set X} (hU : IsOpen U) (hZ : IsClosed Z) {x : X}
    (hx : x ∈ closure (U ∩ Z)) : ∃ y ∈ U ∩ Z, y ⤳ x := by
  obtain ⟨S, hSfin, hSclosed, hSirred, hZeq⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  let T := {C ∈ S | (C ∩ U).Nonempty}
  have hTclosed : IsClosed (⋃₀ T) := by
    rw [Set.sUnion_eq_biUnion]
    exact (hSfin.subset (fun _ hC ↦ hC.1)).isClosed_biUnion (fun C hC ↦ hSclosed C hC.1)
  have hsub : U ∩ Z ⊆ ⋃₀ T := by
    intro z hz
    obtain ⟨C, hCS, hzC⟩ := Set.mem_sUnion.mp (hZeq ▸ hz.2)
    exact Set.mem_sUnion.mpr ⟨C, ⟨hCS, z, hzC, hz.1⟩, hzC⟩
  obtain ⟨C, hC, hxC⟩ := Set.mem_sUnion.mp (closure_minimal hsub hTclosed hx)
  obtain ⟨y, hy⟩ := QuasiSober.sober (hSirred C hC.1) (hSclosed C hC.1)
  have hyZ : y ∈ Z := hZeq.symm ▸ Set.mem_sUnion.mpr ⟨C, hC.1, hy.mem⟩
  exact ⟨y, ⟨(hy.mem_open_set_iff hU).mpr hC.2, hyZ⟩, hy.specializes hxC⟩

/-- Generalizing continuous maps commute with the closure of a locally closed set. -/
theorem preimage_closure_inter_of_generalizing
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NoetherianSpace Y] [QuasiSober Y] {f : X → Y}
    (hc : Continuous f) (hg : GeneralizingMap f)
    {U Z : Set Y} (hU : IsOpen U) (hZ : IsClosed Z) :
    f ⁻¹' closure (U ∩ Z) = closure (f ⁻¹' (U ∩ Z)) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := exists_specializes_of_mem_closure_inter hU hZ hx
    obtain ⟨z, hzx, hfz⟩ := hg hyx
    have hz : z ∈ f ⁻¹' (U ∩ Z) := by
      change f z ∈ U ∩ Z
      rwa [hfz]
    exact closure_mono (Set.singleton_subset_iff.mpr hz) hzx.mem_closure
  · exact closure_minimal (Set.preimage_mono subset_closure)
      (isClosed_closure.preimage hc)

end Langlands.AlgebraicGeometry
