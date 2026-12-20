import Langlands.Endoscopy.GenericIntertwining.CorootFibres

/-! # Restriction detects the signs of non-Levi coroots -/

namespace Langlands.Endoscopy.GenericIntertwining

open scoped Pointwise

universe t i

namespace CorootFibres

variable {T : Type t} {I : Type i} [AddCommGroup T] [DecidableEq T]
  [AddCommGroup I] [DecidableEq I] {P : Finset T} {r s t : T →+ I}
  {a b : T →+ T} {u v : I →+ I}

omit [DecidableEq T] in
private lemma mem_pos {α : T} (hp : α ∈ P) (hne : r α ≠ 0) : r α ∈ positive P r :=
  Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ hp⟩

private lemma of_pos {α : T} (hd : Disjoint (positive P r) (-positive P r))
    (hα : α ∈ P ∪ -P) (hp : r α ∈ positive P r) : α ∈ P := by
  rcases Finset.mem_union.mp hα with h|h
  · exact h
  exfalso
  apply Finset.disjoint_left.mp hd hp
  rw [Finset.mem_neg', ← map_neg]
  apply mem_pos (Finset.mem_neg'.mp h)
  rw [map_neg, neg_ne_zero]
  exact (Finset.mem_erase.mp hp).1

private lemma neg_signed {α : T} (h : α ∈ P ∪ -P) : -α ∈ P ∪ -P := by
  rw [Finset.mem_union, Finset.mem_neg', neg_neg, or_comm, ← Finset.mem_neg' (a := α)]
  exact Finset.mem_union.mp h

private lemma Step.maps_pos (h : Step P r s a u) {β : I} (hβ : β ∈ positive P r) :
    u β ∈ positive P s ∪ -positive P s := by
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hβ).2
  rw [← h.comm]
  have hn : s (a α) ≠ 0 := by rw [h.comm]; exact h.nonzero _ hβ
  rcases Finset.mem_union.mp (h.signed α (Finset.mem_union_left _ hα)) with ha|ha
  · exact Finset.mem_union_left _ (mem_pos ha hn)
  apply Finset.mem_union_right
  rw [Finset.mem_neg', ← map_neg]
  exact mem_pos (Finset.mem_neg'.mp ha) (by rw [map_neg, neg_ne_zero]; exact hn)

theorem Step.maps (h : Step P r s a u) (β : I) (hβ : β ∈ positive P r ∪ -positive P r) :
    u β ∈ positive P s ∪ -positive P s := by
  rcases Finset.mem_union.mp hβ with hp|hn
  · exact h.maps_pos hp
  have hneg := neg_signed (h.maps_pos (Finset.mem_neg'.mp hn))
  rwa [map_neg, neg_neg] at hneg

theorem Symmetry.image_fibre {g : T →+ T} (hg : Symmetry P r g)
    (hd : Disjoint (positive P r) (-positive P r)) {β : I} (hβ : β ∈ positive P r) :
    (P.filter (fun α => r α = β)).image g = P.filter (fun α => r α = β) := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hα
    have he' := (hg.invariant α).trans he
    exact Finset.mem_filter.mpr ⟨of_pos hd (hg.signed _ (Finset.mem_union_left _ hp))
      (he'.symm ▸ hβ), he'⟩
  · exact (Finset.card_image_of_injective _ hg.inj).symm.le

theorem restrict_returning (hp : Disjoint P (-P)) (ha : Step P r s a u)
    (hb : Step P s t b v) (h₀ : ∀ α ∈ P, r α = 0 → a α ∈ P)
    {α : T} (h : α ∈ returning P a b) : r α ∈ weights P r s t u v := by
  obtain ⟨hα, h₁, h₂⟩ := Finset.mem_filter.mp h
  have hβ : r α ∈ positive P r := mem_pos hα fun he =>
    Finset.disjoint_left.mp hp (h₀ _ hα he) (Finset.mem_neg'.mpr h₁)
  have hγ : -u (r α) ∈ positive P s := by
    rw [← ha.comm, ← map_neg]
    exact mem_pos h₁ (by rw [map_neg, neg_ne_zero, ha.comm]; exact ha.nonzero _ hβ)
  refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hβ, hβ, hγ, ?_⟩
  rw [← ha.comm, ← hb.comm]
  apply mem_pos h₂
  rw [hb.comm, ha.comm]
  have hn := hb.nonzero _ hγ
  rwa [map_neg, neg_ne_zero] at hn

theorem full_fibre (hs : Disjoint (positive P s) (-positive P s))
    (ht : Disjoint (positive P t) (-positive P t)) (ha : Step P r s a u)
    (hb : Step P s t b v) {β : I} (hβ : β ∈ weights P r s t u v) :
    (returning P a b).filter (fun α => r α = β) = P.filter (fun α => r α = β) := by
  obtain ⟨_, _, h₁, h₂⟩ := Finset.mem_filter.mp hβ
  ext α
  simp only [returning, Finset.mem_filter]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, ?_⟩
  rintro ⟨hα, rfl⟩
  have hsig := ha.signed _ (Finset.mem_union_left _ hα)
  refine ⟨⟨hα, of_pos hs (neg_signed hsig) ?_, of_pos ht (hb.signed _ hsig) ?_⟩, rfl⟩
  · rwa [map_neg, ha.comm]
  · rwa [hb.comm, ha.comm]

end CorootFibres

open CorootFibres

theorem corootFibres : CorootFibresStatement.{t,i} := by
  intro T I _ _ _ _ P r s t a b u v hp hr hs ht ha hb h₀
  refine ⟨ha.maps, hb.maps, ?_, ?_⟩
  · ext β
    rw [Finset.mem_image]
    constructor
    · rintro ⟨α, hα, rfl⟩
      exact restrict_returning hp ha hb h₀ hα
    · intro hβ
      have hpβ := (Finset.mem_filter.mp hβ).2.1
      obtain ⟨α, hα, he⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hpβ).2
      have h : α ∈ P.filter (fun α => r α = β) := Finset.mem_filter.mpr ⟨hα, he⟩
      rw [← full_fibre hs ht ha hb hβ] at h
      exact ⟨α, Finset.mem_of_mem_filter _ h, he⟩
  · intro β hβ
    rw [full_fibre hs ht ha hb hβ]
    exact ⟨rfl, fun _ hg => hg.image_fibre hr (Finset.mem_filter.mp hβ).2.1⟩

end Langlands.Endoscopy.GenericIntertwining
