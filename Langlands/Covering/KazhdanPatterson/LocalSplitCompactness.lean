import Langlands.Covering.KazhdanPatterson.LocalSplitTopology
import Langlands.Group.LeftQuotient
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Tactic.Group

/-!
# Compactness for the topology of an open local splitting

Let `π : E →* G` be a surjective homomorphism with finite kernel onto a locally compact
Hausdorff topological group, and give `E` the topology of an open local splitting. Then `π` is
proper: preimages of compact sets are compact. Consequently `E` is σ-compact when `G` is, and
`(π⁻¹ P) \ E` is compact when a compact subset of `G` meets every right coset of `P`.
Double cosets of preimages correspond to double cosets downstairs.
-/

namespace Langlands.KazhdanPatterson

open Set

namespace LocalSplitData

variable {E G : Type*} [Group E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {π : E →* G} (D : LocalSplitData π)

/-- For a surjective projection with finite kernel, preimages of compact sets are compact. -/
theorem isCompact_preimage [LocallyCompactSpace G] [T2Space G] (hπ : Function.Surjective π)
    (hfin : (π.ker : Set E).Finite) {K : Set G} (hK : IsCompact K) :
    @IsCompact E D.topology (π ⁻¹' K) := by
  let : TopologicalSpace E := D.topology
  have : IsTopologicalGroup E := D.isTopologicalGroup
  have : LocallyCompactSpace E := D.locallyCompactSpace
  obtain ⟨W, hWc, hW1⟩ := exists_compact_mem_nhds (1 : E)
  have hO : IsOpen (π '' interior W) := D.isOpenMap_projection _ isOpen_interior
  have hne : (interior (π '' interior W)).Nonempty := by
    rw [hO.interior_eq]
    exact ⟨1, 1, mem_interior_iff_mem_nhds.mpr hW1, map_one π⟩
  obtain ⟨t, ht⟩ := compact_covered_by_mul_left_translates hK hne
  choose g hg using fun a : G => hπ a
  have hcover : π ⁻¹' K ⊆ ⋃ a ∈ t, ⋃ z ∈ (π.ker : Set E),
      (fun y => (g a)⁻¹ * y * z) '' W := by
    intro x hx
    obtain ⟨a, ha, hax⟩ := mem_iUnion₂.mp (ht hx)
    obtain ⟨y, hy, hyx⟩ := hax
    refine mem_iUnion₂.mpr ⟨a, ha, mem_iUnion₂.mpr
      ⟨((g a)⁻¹ * y)⁻¹ * x, ?_, y, interior_subset hy, ?_⟩⟩
    · change π (((g a)⁻¹ * y)⁻¹ * x) = 1
      rw [map_mul, map_inv, map_mul, map_inv, hg, hyx]
      group
    · show (g a)⁻¹ * y * (((g a)⁻¹ * y)⁻¹ * x) = x
      exact mul_inv_cancel_left _ _
  refine IsCompact.of_isClosed_subset ?_ (hK.isClosed.preimage D.continuous_projection) hcover
  refine t.isCompact_biUnion fun a _ => ?_
  exact hfin.isCompact_biUnion fun z _ => hWc.image (by fun_prop)

/-- For a surjective projection with finite kernel, the total group of a σ-compact group is
σ-compact. -/
theorem sigmaCompactSpace_of_finite_kernel [LocallyCompactSpace G] [T2Space G] [SigmaCompactSpace G]
    (hπ : Function.Surjective π) (hfin : (π.ker : Set E).Finite) :
    @SigmaCompactSpace E D.topology := by
  let : TopologicalSpace E := D.topology
  refine ⟨⟨fun k => π ⁻¹' compactCovering G k,
    fun k => D.isCompact_preimage hπ hfin (isCompact_compactCovering G k), ?_⟩⟩
  rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]

/-- If a compact subset of `G` meets every right coset of `P`, then `(π⁻¹ P) \ E` is compact. -/
theorem compactSpace_leftQuotient_comap [LocallyCompactSpace G] [T2Space G]
    (hπ : Function.Surjective π) (hfin : (π.ker : Set E).Finite) (P : Subgroup G) {K : Set G}
    (hK : IsCompact K) (hKP : Induction.quotientMap P '' K = univ) :
    @CompactSpace (Induction.LeftQuotient (P.comap π))
      (@instTopologicalSpaceQuotient E _ D.topology) := by
  let : TopologicalSpace E := D.topology
  refine ⟨?_⟩
  have himage : Induction.quotientMap (P.comap π) '' (π ⁻¹' K) = univ := by
    refine eq_univ_of_forall fun x => ?_
    induction x using Quotient.inductionOn with
    | h y =>
      have hy : Induction.quotientMap P (π y) ∈ Induction.quotientMap P '' K := by
        rw [hKP]
        trivial
      obtain ⟨k, hk, hky⟩ := hy
      have hrel : π y * k⁻¹ ∈ P := QuotientGroup.rightRel_apply.mp (Quotient.exact hky)
      obtain ⟨b, hb⟩ := hπ (π y * k⁻¹)
      refine ⟨b⁻¹ * y, ?_, Quotient.sound ?_⟩
      · change π (b⁻¹ * y) ∈ K
        rw [map_mul, map_inv, hb, mul_inv_rev, inv_inv, inv_mul_cancel_right]
        exact hk
      · change QuotientGroup.rightRel (P.comap π) (b⁻¹ * y) y
        rw [QuotientGroup.rightRel_apply]
        change π (y * (b⁻¹ * y)⁻¹) ∈ P
        rw [show y * (b⁻¹ * y)⁻¹ = b by group, hb]
        exact hrel
  rw [← himage]
  exact (D.isCompact_preimage hπ hfin hK).image continuous_quotient_mk'

end LocalSplitData

/-- Along a surjective homomorphism, representatives of the double cosets downstairs lift to
representatives of the double cosets of the preimages. -/
theorem doubleCoset_comap_bijective {E G : Type*} [Group E] [Group G] {π : E →* G}
    (hπ : Function.Surjective π) (P Q : Subgroup G) {A : Type*} (r : A → G) (r' : A → E)
    (hr : ∀ a, π (r' a) = r a) (h : Function.Bijective (fun a => DoubleCoset.mk P Q (r a)⁻¹)) :
    Function.Bijective (fun a => DoubleCoset.mk (P.comap π) (Q.comap π) (r' a)⁻¹) := by
  constructor
  · intro a b hab
    apply h.1
    obtain ⟨p, hp, q, hq, he⟩ := DoubleCoset.eq.mp hab
    refine DoubleCoset.eq.mpr ⟨π p, hp, π q, hq, ?_⟩
    rw [← hr, ← hr, ← map_inv, ← map_inv, he, map_mul, map_mul]
  · intro x
    obtain ⟨y, rfl⟩ : ∃ y, DoubleCoset.mk (P.comap π) (Q.comap π) y = x :=
      ⟨_, DoubleCoset.out_eq' x⟩
    obtain ⟨a, ha⟩ := h.2 (DoubleCoset.mk P Q (π y))
    obtain ⟨p, hp, q, hq, he⟩ := DoubleCoset.eq.mp ha
    obtain ⟨p', rfl⟩ := hπ p
    refine ⟨a, DoubleCoset.eq.mpr ⟨p', hp, (p' * (r' a)⁻¹)⁻¹ * y, ?_, ?_⟩⟩
    · change π ((p' * (r' a)⁻¹)⁻¹ * y) ∈ Q
      rw [map_mul, map_inv, map_mul, map_inv, hr, he, inv_mul_cancel_left]
      exact hq
    · exact (mul_inv_cancel_left _ _).symm

end Langlands.KazhdanPatterson
