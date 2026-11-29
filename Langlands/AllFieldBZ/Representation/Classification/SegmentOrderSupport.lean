import Langlands.AllFieldBZ.Representation.Classification.SegmentReplacementRelations
import Mathlib.Tactic

/-! Support and ordering of actual local-field segments. -/

namespace Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData

universe uF uV

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

namespace Segment

theorem member_mem_support (Δ : Segment.{uV, uF} T) {i : ℕ} (hi : i < Δ.length) :
    Δ.member i ∈ Δ.support := ⟨i, hi, rfl⟩

theorem base_mem_support (Δ : Segment.{uV, uF} T) : Δ.base ∈ Δ.support := by
  simpa using Δ.member_mem_support Δ.length_pos

theorem last_mem_support (Δ : Segment.{uV, uF} T) : Δ.last ∈ Δ.support :=
  Δ.member_mem_support (Nat.sub_lt Δ.length_pos Nat.one_pos)

theorem IsLinked.symm {Δ₁ Δ₂ : Segment.{uV, uF} T} (h : Δ₁.IsLinked Δ₂) :
    Δ₂.IsLinked Δ₁ := by
  obtain ⟨h₁, h₂, Δ, hΔ⟩ := h
  exact ⟨h₂, h₁, Δ, hΔ.trans (Set.union_comm _ _)⟩

theorem isLinked_comm (Δ₁ Δ₂ : Segment.{uV, uF} T) : Δ₁.IsLinked Δ₂ ↔ Δ₂.IsLinked Δ₁ :=
  ⟨IsLinked.symm, IsLinked.symm⟩

theorem not_isLinked_self (Δ : Segment.{uV, uF} T) : ¬ Δ.IsLinked Δ :=
  fun h => h.1 subset_rfl

theorem Precedes.isLinked {Δ₁ Δ₂ : Segment.{uV, uF} T} (h : Δ₁.Precedes Δ₂) :
    Δ₁.IsLinked Δ₂ := h.1

private theorem support_subset_of_base_eq_length_le
    {Δ Γ : Segment.{uV,uF} T} (hb : Δ.base = Γ.base) (hl : Δ.length ≤ Γ.length) :
    Δ.support ⊆ Γ.support := by
  rintro ρ ⟨i, hi, rfl⟩
  exact ⟨i, lt_of_lt_of_le hi hl, by simp only [member, hb]⟩

/-- Linked segments have a precedence relation in at least one direction. -/
theorem IsLinked.precedes_or_precedes {Δ Γ : Segment.{uV,uF} T}
    (h : Δ.IsLinked Γ) : Δ.Precedes Γ ∨ Γ.Precedes Δ := by
  have hbase : Δ.base ≠ Γ.base := by
    intro hb
    rcases le_total Δ.length Γ.length with hl | hl
    · exact h.1 (support_subset_of_base_eq_length_le hb hl)
    · exact h.2.1 (support_subset_of_base_eq_length_le hb.symm hl)
  obtain ⟨U, hU⟩ := h.2.2
  have hΔ : Δ.base ∈ U.support := by
    rw [hU]
    exact Or.inl Δ.base_mem_support
  have hΓ : Γ.base ∈ U.support := by
    rw [hU]
    exact Or.inr Γ.base_mem_support
  obtain ⟨a, _, ha⟩ := hΔ
  obtain ⟨b, _, hb⟩ := hΓ
  have hab : a ≠ b := by
    intro he
    apply hbase
    rw [← ha, ← hb, he]
  rcases lt_or_gt_of_ne hab with hab | hba
  · left
    refine ⟨h, b - a, Nat.sub_pos_of_lt hab, ?_⟩
    rw [← ha, ← hb]
    simp only [member, CuspidalDatum.twist_twist]
    congr 1
    rw [Nat.cast_sub (Nat.le_of_lt hab)]
    ring
  · right
    refine ⟨h.symm, a - b, Nat.sub_pos_of_lt hba, ?_⟩
    rw [← ha, ← hb]
    simp only [member, CuspidalDatum.twist_twist]
    congr 1
    rw [Nat.cast_sub (Nat.le_of_lt hba)]
    ring

end Segment

/-- The list version of the condition that no earlier segment precedes a later one. -/
def IsPrecedenceOrderedList (T : F.TopologicalData) (l : List (Segment.{uV,uF} T)) : Prop :=
  l.Pairwise fun Δ Γ => ¬ Δ.Precedes Γ

theorem isPrecedenceOrdered_iff_list {r : ℕ} (Δ : Fin r → Segment.{uV,uF} T) :
    IsPrecedenceOrdered Δ ↔ T.IsPrecedenceOrderedList (List.ofFn Δ) := by
  unfold IsPrecedenceOrdered IsPrecedenceOrderedList
  rw [List.pairwise_ofFn]

end Langlands.AllFieldBZ.LocalFieldPackage.TopologicalData
