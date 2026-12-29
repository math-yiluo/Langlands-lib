import Langlands.Representation.Jacquet.DirectedCoinvariants
import Mathlib.Topology.Algebra.Group.Subgroup

/-! # Compact subgroups inside a given ambient subgroup -/

namespace Langlands.Jacquet

universe uG

variable {G : Type uG} [Group G] [TopologicalSpace G] (U : Subgroup G)

/-- Index compact subgroups inside `U` by subgroups of the original group. -/
abbrev CompactSubgroupIn := {K : Subgroup G // K ≤ U ∧ IsCompact (K : Set G)}

/-- Containment of compact sets in compact subgroups, expressed in the ambient group. -/
theorem exists_compactSubgroupIn_superset
    (hU : ∀ C : Set U, IsCompact C → ∃ K : Subgroup U, IsCompact (K : Set U) ∧ C ⊆ K)
    {s : Set G} (hs : IsCompact s) (hsU : s ⊆ U) :
    ∃ K : CompactSubgroupIn U, s ⊆ K.val := by
  have hc : IsCompact (Subtype.val ⁻¹' s : Set U) := by
    rw [Subtype.isCompact_iff, Set.image_preimage_eq_of_subset]
    · exact hs
    · rwa [Subtype.range_coe]
  obtain ⟨K, hK, hSK⟩ := hU _ hc
  refine ⟨⟨K.map U.subtype, ?_, hK.image continuous_subtype_val⟩, ?_⟩
  · rintro _ ⟨g, _, rfl⟩
    exact g.property
  · exact fun g hg => ⟨⟨g, hsU hg⟩, hSK hg, rfl⟩

/-- If every compact subset of `U` lies in a compact subgroup of `U`,
then the ambient compact subgroups inside `U` form a directed cover. -/
theorem isDirectedCover_compactSubgroupIn
    (hU : ∀ C : Set U, IsCompact C → ∃ K : Subgroup U, IsCompact (K : Set U) ∧ C ⊆ K) :
    IsDirectedCover U (fun K : CompactSubgroupIn U => K.val) := by
  constructor
  · intro A B
    obtain ⟨K, hK⟩ := exists_compactSubgroupIn_superset U hU
      (A.property.2.union B.property.2) (Set.union_subset A.property.1 B.property.1)
    exact ⟨K, fun _ h => hK (Or.inl h), fun _ h => hK (Or.inr h)⟩
  · intro g
    constructor
    · intro hg
      obtain ⟨K, hK⟩ := exists_compactSubgroupIn_superset U hU isCompact_singleton
        (Set.singleton_subset_iff.mpr hg)
      exact ⟨K, hK rfl⟩
    · rintro ⟨K, hg⟩
      exact K.property.1 hg

end Langlands.Jacquet
