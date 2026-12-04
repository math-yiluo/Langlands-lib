import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Order.Fin.Basic

/-! # The multiplicity-one block assignment from endpoint counts -/

namespace Langlands.Combinatorics

universe u v

variable {I : Type u} [Fintype I] {α : Type v} [DecidableEq α]
  (len : I → ℕ) (hlen : ∀ i, 0 < len i)
  (block : I → ℕ) (endpoint : ℕ → α)
  (value : ((i : I) × Fin (len i)) → α)
  (assign : ∀ i : I, Fin (len i) → ℕ)

/-- The positions of a family of words, indexed by the word and the position in it. -/
private abbrev Pos : Type u := (i : I) × Fin (len i)

private abbrev last (i : I) : Fin (len i) :=
  ⟨len i - 1, Nat.sub_lt (hlen i) Nat.zero_lt_one⟩

/-- In a block assignment that is nondecreasing along each source word,
the original endpoint counts and block sizes determine every assignment.
Each word has the designated endpoint of its original block. Later words
omit all designated endpoints of earlier blocks. -/
theorem eq_block_of_monotone_of_endpoint_counts
    (hmon : ∀ i, Monotone (assign i))
    (hend : ∀ i, value ⟨i, last len hlen i⟩ = endpoint (block i))
    (hsep : ∀ (p : (i : I) × Fin (len i)) (q : ℕ), q < block p.1 → value p ≠ endpoint q)
    (hcounts : ∀ q,
      (Finset.univ.filter fun p : (i : I) × Fin (len i) =>
        assign p.1 p.2 = q ∧ value p = endpoint q).card =
        (Finset.univ.filter fun p : (i : I) × Fin (len i) =>
          block p.1 = q ∧ value p = endpoint q).card)
    (hsizes : ∀ q, (Finset.univ.filter fun p : (i : I) × Fin (len i) => assign p.1 p.2 = q).card =
      (Finset.univ.filter fun p : (i : I) × Fin (len i) => block p.1 = q).card) :
    ∀ i j, assign i j = block i := by
  let expectedSlots (q : ℕ) : Finset (Pos len) := Finset.univ.filter (fun p => block p.1 = q)
  let assignedSlots (q : ℕ) : Finset (Pos len) := Finset.univ.filter (fun p => assign p.1 p.2 = q)
  let expectedEndpoints (q : ℕ) : Finset (Pos len) :=
    Finset.univ.filter (fun p => block p.1 = q ∧ value p = endpoint q)
  let assignedEndpoints (q : ℕ) : Finset (Pos len) :=
    Finset.univ.filter (fun p => assign p.1 p.2 = q ∧ value p = endpoint q)
  have memExpectedSlots (q : ℕ) (p : Pos len) : p ∈ expectedSlots q ↔ block p.1 = q := by simp [expectedSlots]
  have memAssignedSlots (q : ℕ) (p : Pos len) : p ∈ assignedSlots q ↔ assign p.1 p.2 = q := by simp [assignedSlots]
  have memExpectedEndpoints (q : ℕ) (p : Pos len) :
      p ∈ expectedEndpoints q ↔ block p.1 = q ∧ value p = endpoint q := by simp [expectedEndpoints]
  have memAssignedEndpoints (q : ℕ) (p : Pos len) :
      p ∈ assignedEndpoints q ↔ assign p.1 p.2 = q ∧ value p = endpoint q := by simp [assignedEndpoints]
  have hblocks (q : ℕ) : assignedSlots q = expectedSlots q := by
    induction q using Nat.strong_induction_on with
    | h q ih =>
      have hsub : assignedEndpoints q ⊆ expectedEndpoints q := by
        intro p hp
        obtain ⟨hassign, hv⟩ := (memAssignedEndpoints q p).mp hp
        rcases lt_trichotomy (block p.1) q with hlt | he | hgt
        · have hb : p ∈ expectedSlots (block p.1) := (memExpectedSlots _ _).mpr rfl
          rw [← ih _ hlt] at hb
          exact (hlt.ne (((memAssignedSlots _ _).mp hb).symm.trans hassign)).elim
        · exact (memExpectedEndpoints q p).mpr ⟨he, hv⟩
        · exact (hsep p q hgt hv).elim
      have hendSets : assignedEndpoints q = expectedEndpoints q :=
        Finset.eq_of_subset_of_card_le hsub (hcounts q).ge
      have hfull : expectedSlots q ⊆ assignedSlots q := by
        intro p hp
        have hb := (memExpectedSlots q p).mp hp
        let lastPos : Pos len := ⟨p.1, last len hlen p.1⟩
        have hlast : lastPos ∈ expectedEndpoints q :=
          (memExpectedEndpoints q lastPos).mpr ⟨hb, (hend p.1).trans (congrArg endpoint hb)⟩
        rw [← hendSets] at hlast
        have hassign := ((memAssignedEndpoints q lastPos).mp hlast).1
        have hle : p.2 ≤ last len hlen p.1 := by
          have hlt := p.2.isLt
          change p.2.val ≤ len p.1 - 1
          omega
        have hq : assign p.1 p.2 ≤ q := (hmon p.1 hle).trans_eq hassign
        rcases lt_or_eq_of_le hq with hlt | he
        · have ht : p ∈ assignedSlots (assign p.1 p.2) := (memAssignedSlots _ _).mpr rfl
          rw [ih _ hlt] at ht
          exact (hlt.ne (((memExpectedSlots _ _).mp ht).symm.trans hb)).elim
        · exact (memAssignedSlots q p).mpr he
      exact (Finset.eq_of_subset_of_card_le hfull (hsizes q).le).symm
  intro i j
  have hm : (⟨i, j⟩ : Pos len) ∈ expectedSlots (block i) := (memExpectedSlots _ _).mpr rfl
  rw [← hblocks] at hm
  exact (memAssignedSlots _ _).mp hm

end Langlands.Combinatorics
