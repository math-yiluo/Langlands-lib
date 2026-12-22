import Langlands.Endoscopy.CoTempered.FlagParabolicClassification

/-! # Order and maximality of rational flag stabilizers -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.RationalRealization.StandardFlags
open Aubert.General
universe u v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]
    {D : RationalRealization F G} {E : Type u} [Field E] [TopologicalSpace E] [Algebra F E]
    {Idx : Type v} [Fintype Idx] (B : D.StandardFlags E Idx)

@[simp] theorem stabilizer_singleton (i : Idx) : B.stabilizer {i} = B.P i := by
  ext g
  simp [mem_stabilizer]

@[simp] theorem stabilizer_empty : B.stabilizer ∅ = ⊤ := by
  ext g
  simp [mem_stabilizer]

theorem stabilizer_union (s t : Set Idx) :
    B.stabilizer (s ∪ t) = B.stabilizer s ⊓ B.stabilizer t := by
  ext g
  simp only [Subgroup.mem_inf, mem_stabilizer, Set.mem_union]
  exact ⟨fun h => ⟨fun i hi => h i (.inl hi), fun i hi => h i (.inr hi)⟩,
    fun h i hi => hi.elim (h.1 i) (h.2 i)⟩

/-- A separating point detects any omitted condition in an intersection. -/
theorem stabilizer_le_iff (s t : Set Idx) : B.stabilizer s ≤ B.stabilizer t ↔ t ⊆ s := by
  constructor
  · intro h i hi
    by_contra hn
    obtain ⟨x, hx⟩ := B.separate i
    have hs : x ∈ B.stabilizer s := (B.mem_stabilizer s x).mpr fun j hj =>
      (hx j).mpr fun e => hn (e.symm ▸ hj)
    exact (hx i).mp ((B.mem_stabilizer t x).mp (h hs) i hi) rfl
  · intro h x hx
    exact (B.mem_stabilizer t x).mpr fun i hi => (B.mem_stabilizer s x).mp hx i (h hi)

/-- Flags indexed by subsets with reverse inclusion embed in the subgroup lattice. -/
def stabilizerOrderEmbedding : (Set Idx)ᵒᵈ ↪o Subgroup G where
  toFun s := B.stabilizer (OrderDual.ofDual s)
  inj' := by
    intro s t h
    exact le_antisymm ((B.stabilizer_le_iff _ _).mp h.le) ((B.stabilizer_le_iff _ _).mp h.ge)
  map_rel_iff' := B.stabilizer_le_iff _ _

theorem stabilizer_eq_top_iff (s : Set Idx) : B.stabilizer s = ⊤ ↔ s = ∅ := by
  rw [← top_le_iff, ← B.stabilizer_empty, stabilizer_le_iff, Set.subset_empty_iff]

theorem conjugate_stabilizer_le_iff (g : G) (s t : Set Idx) :
    conjugateSubgroup g (B.stabilizer s) ≤ conjugateSubgroup g (B.stabilizer t) ↔ t ⊆ s := by
  rw [← B.stabilizer_le_iff]
  constructor
  · intro h x hx
    have e : g⁻¹ * (g * x * g⁻¹) * g = x := by group
    rw [← e]
    apply (mem_conjugateSubgroup _ _ _).mp
    apply h
    rwa [mem_conjugateSubgroup, e]
  · intro h x hx
    exact (mem_conjugateSubgroup _ _ _).mpr (h ((mem_conjugateSubgroup _ _ _).mp hx))

/-- A fixed conjugate of a standard flag stabilizer is maximal proper precisely
when the flag imposes a single distinct maximal condition. -/
theorem conjugate_stabilizer_maximal_iff (g : G) (s : Set Idx) :
    Maximal (fun Q => Q ∈ D.parabolics ∧ Q ≠ ⊤) (conjugateSubgroup g (B.stabilizer s)) ↔
      ∃ i, s = {i} := by
  constructor
  · intro h
    have hs : s.Nonempty := by
      by_contra hn
      apply h.1.2
      rw [Set.not_nonempty_iff_eq_empty.mp hn, stabilizer_empty]
      ext x
      simp
    obtain ⟨i, hi⟩ := hs
    have hsub : ({i} : Set Idx) ⊆ s := Set.singleton_subset_iff.mpr hi
    have hm := (B.maximal_iff (conjugateSubgroup g (B.stabilizer {i}))).mpr
      ⟨i, g, by rw [stabilizer_singleton]⟩
    have hle := (B.conjugate_stabilizer_le_iff g _ _).mpr hsub
    exact ⟨i, Set.Subset.antisymm ((B.conjugate_stabilizer_le_iff g _ _).mp (h.2 hm.1 hle)) hsub⟩
  · rintro ⟨i, rfl⟩
    exact (B.maximal_iff _).mpr ⟨i, g, by rw [stabilizer_singleton]⟩

theorem stabilizer_maximal_iff (s : Set Idx) :
    Maximal (fun Q => Q ∈ D.parabolics ∧ Q ≠ ⊤) (B.stabilizer s) ↔ ∃ i, s = {i} := by
  have h : conjugateSubgroup (1 : G) (B.stabilizer s) = B.stabilizer s := by ext; simp
  rw [← h, B.conjugate_stabilizer_maximal_iff]

include B in
theorem parabolic_eq_top_of_isEmpty [IsEmpty Idx] (P : Subgroup G) (hp : P ∈ D.parabolics) :
    P = ⊤ := by
  obtain ⟨s, g, rfl⟩ := (B.parabolic_iff P).mp hp
  ext x
  simp [mem_stabilizer]

end Langlands.Endoscopy.CoTempered.RationalRealization.StandardFlags
