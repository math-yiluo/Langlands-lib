import Langlands.Representation.Jacquet.Coinvariants

/-! # Coinvariant relations for a directed union of subgroups -/

namespace Langlands.Jacquet

universe uR uG uV uI

variable {R : Type uR} [CommRing R] {G : Type uG} [Group G]
  {V : Type uV} [AddCommGroup V] [Module R V]
  (ρ : Representation R G V)

/-- Enlarging the subgroup adds coinvariant relations. -/
theorem monotone_relations : Monotone (relations ρ) := by
  intro A B h
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a, v⟩, rfl⟩
  exact sub_mem_relations ρ B ⟨a, h a.property⟩ v

/-- Vanishing of a class persists for every larger subgroup. -/
theorem mk_eq_zero_mono {A B : Subgroup G} (h : A ≤ B) {v : V}
    (hv : mk ρ A v = 0) : mk ρ B v = 0 :=
  (mk_eq_zero ρ B v).mpr (monotone_relations ρ h ((mk_eq_zero ρ A v).mp hv))

variable {ι : Type uI} {U : Subgroup G} (K : ι → Subgroup G)

/-- A set-theoretic cover suffices for the equality of relation spans. -/
theorem relations_eq_iSup_of_cover (hU : ∀ g, g ∈ U ↔ ∃ i, g ∈ K i) :
    relations ρ U = ⨆ i, relations ρ (K i) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨g, v⟩, rfl⟩
    obtain ⟨i, hi⟩ := (hU g).mp g.property
    exact (le_iSup (fun j => relations ρ (K j)) i) (sub_mem_relations ρ (K i) ⟨g, hi⟩ v)
  · exact iSup_le fun i => monotone_relations ρ fun g hg => (hU g).mpr ⟨i, hg⟩

/-- A directed family of ambient subgroups with union exactly `U`. -/
def IsDirectedCover (U : Subgroup G) (L : ι → Subgroup G) : Prop :=
  Directed (· ≤ ·) L ∧ ∀ g, g ∈ U ↔ ∃ i, g ∈ L i

/-- Every member of a directed cover lies in the union. -/
theorem IsDirectedCover.le {L : ι → Subgroup G} (h : IsDirectedCover U L) (i : ι) :
    L i ≤ U := fun g hg => (h.2 g).mpr ⟨i, hg⟩

/-- A relation for the union is already a relation for one member. -/
theorem mk_eq_zero_iff_of_directed (h : IsDirectedCover U K) (v : V) :
    mk ρ U v = 0 ↔ ∃ i, mk ρ (K i) v = 0 := by
  obtain ⟨i, -⟩ := (h.2 1).mp U.one_mem
  have : Nonempty ι := ⟨i⟩
  have hrel : Directed (· ≤ ·) (fun j => relations ρ (K j)) := by
    intro a b
    obtain ⟨c, ha, hb⟩ := h.1 a b
    exact ⟨c, monotone_relations ρ ha, monotone_relations ρ hb⟩
  simp only [mk_eq_zero, relations_eq_iSup_of_cover ρ K h.2,
    Submodule.mem_iSup_of_directed _ hrel]

/-- A finite set of classes vanishes if and only if one member suffices for all of them. -/
theorem forall_mk_eq_zero_iff_of_directed (h : IsDirectedCover U K)
    {s : Set V} (hs : s.Finite) :
    (∀ v ∈ s, mk ρ U v = 0) ↔ ∃ i, ∀ v ∈ s, mk ρ (K i) v = 0 := by
  constructor
  · induction s, hs using Set.Finite.induction_on with
    | empty =>
      obtain ⟨i, -⟩ := (h.2 1).mp U.one_mem
      exact fun _ => ⟨i, by simp⟩
    | @insert v s _ _ ih =>
      intro hv
      obtain ⟨i, hi⟩ := (mk_eq_zero_iff_of_directed ρ K h v).mp (hv v (Set.mem_insert v s))
      obtain ⟨j, hj⟩ := ih fun w hw => hv w (Set.mem_insert_of_mem v hw)
      obtain ⟨l, hil, hjl⟩ := h.1 i j
      refine ⟨l, ?_⟩
      rintro w (rfl | hw)
      · exact mk_eq_zero_mono ρ hil hi
      · exact mk_eq_zero_mono ρ hjl (hj w hw)
  · rintro ⟨i, hi⟩ v hv
    exact (mk_eq_zero_iff_of_directed ρ K h v).mpr ⟨i, hi v hv⟩

end Langlands.Jacquet
