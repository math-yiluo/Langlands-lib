import Langlands.Endoscopy.Packet.CuspidalChain
import Mathlib.Data.Finset.Sort

/-! # Ordering the Jordan blocks in the reductions for the tempered sign equation -/

noncomputable section
namespace Langlands.Endoscopy.Packet.JordanOrder
open scoped Classical

variable {α ι : Type*} (a : ι → ℕ) (ρ : ι → α) (χ : ι → ℂ)

/-- Multiplicity one for the pairs of base and length. -/
def Distinct : Prop := ∀ i j, ρ i = ρ j → a i = a j → i = j

/-- Two blocks consecutive in the increasing order over their common base. -/
def Adjacent (i j : ι) : Prop := ρ i = ρ j ∧ a i < a j ∧
  ∀ k, ρ k = ρ j → a k < a j → a k ≤ a i

/-- The shortest length over its base. -/
def First (i : ι) : Prop := ∀ k, ρ k = ρ i → a i ≤ a k

/-- The length can be decreased by two and remain positive and strictly above
all preceding lengths. This includes a first length greater than two. -/
def Gap (i : ι) : Prop := 2 < a i ∧ ∀ k, ρ k = ρ i → a k < a i → a k + 2 < a i

def Alternating : Prop := ∀ i j, Adjacent a ρ i j → χ i ≠ χ j

/-- The generator conditions for strong positivity in the discrete case. -/
def Strong : Prop := Alternating a ρ χ ∧ ∀ i, First a ρ i → Even (a i) → χ i = -1

variable {a ρ χ} [Fintype ι]

theorem Distinct.enumeration (hd : Distinct a ρ) (b : α) :
    ∃ (t : ℕ) (f : Fin t ≃ ↥(blockFiber ρ b)), StrictMono (fun j => a (f j)) := by
  let len : ↥(blockFiber ρ b) → ℕ := fun j => a j
  have hi : Function.Injective len := by
    intro j k h
    apply Subtype.ext
    exact hd j k (((Finset.mem_filter.mp j.property).2).trans
      (Finset.mem_filter.mp k.property).2.symm) h
  let := LinearOrder.lift' len hi
  let f := Fintype.orderIsoFinOfCardEq ↥(blockFiber ρ b) rfl
  exact ⟨_, f.toEquiv, fun _ _ h => f.strictMono h⟩

omit [Fintype ι] in
private theorem step {i j : ι} (h : Adjacent a ρ i j) (hn : ¬Gap a ρ j)
    (hp : Even (a i) ↔ Even (a j)) : a j = a i + 2 := by
  have hle : a j ≤ a i + 2 := by
    by_contra! hlt
    apply hn
    refine ⟨by omega, fun k hk hl => ?_⟩
    have := h.2.2 k hk hl
    omega
  have := h.2.1
  simp only [Nat.even_iff] at hp
  omega

theorem chain_of_no_gap (hd : Distinct a ρ) (ha : ∀ i, 0 < a i)
    (hp : ∀ i j, ρ i = ρ j → (Even (a i) ↔ Even (a j)))
    (hs : Strong a ρ χ) (hn : ∀ i, ¬Gap a ρ i) (b : α) : IsCuspidalChain a ρ χ b := by
  obtain ⟨t, f, hf⟩ := hd.enumeration b
  have hb (i : Fin t) : ρ (f i) = b := (Finset.mem_filter.mp (f i).property).2
  have hadj (i j : Fin t) (h : i.val + 1 = j.val) : Adjacent a ρ (f i) (f j) := by
    refine ⟨(hb i).trans (hb j).symm, hf (show i < j by omega), ?_⟩
    intro k hk hlt
    obtain ⟨m, hm⟩ := f.surjective ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.trans (hb j)⟩⟩
    have he : (f m).val = k := congrArg Subtype.val hm
    rw [← he] at hlt ⊢
    have : m < j := hf.lt_iff_lt.mp hlt
    exact hf.monotone (show m ≤ i by omega)
  refine ⟨t, f, fun i j h => hs.1 _ _ (hadj i j h), ?_⟩
  by_cases ht : 0 < t
  · let z : Fin t := ⟨0,ht⟩
    have hz : First a ρ (f z) := by
      intro k hk
      obtain ⟨m, hm⟩ := f.surjective ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk.trans (hb z)⟩⟩
      rw [← show (f m).val = k from congrArg Subtype.val hm]
      exact hf.monotone (show z ≤ m from Nat.zero_le _)
    have hz' : a (f z) ≤ 2 := by
      by_contra! h
      exact hn _ ⟨h, fun k hk hl => False.elim ((hz k hk).not_gt hl)⟩
    have he (i : Fin t) : a (f i) = 2 * i.val + a (f z) := by
      obtain ⟨i,hi⟩ := i
      induction i with
      | zero => simp [z]
      | succ i ih =>
        have hi' : i < t := by omega
        have h := hadj ⟨i,hi'⟩ ⟨i+1,hi⟩ rfl
        rw [step h (hn _) (hp _ _ h.1), ih hi']
        change 2 * i + a (f z) + 2 = 2 * (i + 1) + a (f z)
        omega
    have hpos := ha (f z)
    rcases (show a (f z) = 1 ∨ a (f z) = 2 by omega) with h | h
    · exact Or.inl (fun i => (he i).trans (by rw [h]))
    · refine Or.inr ⟨fun i => (he i).trans (by rw [h]; omega), ?_⟩
      intro i hi
      rw [show i = z from Fin.ext hi]
      exact hs.2 _ hz (by rw [h]; decide)
  · exact Or.inl (fun i => False.elim (ht (Nat.zero_lt_of_lt i.isLt)))

/-- The second, third and fourth reductions, in that order, or the terminal chains.
The conditions preceding each reduction hold simultaneously over all bases. -/
theorem alternatives (hd : Distinct a ρ) (ha : ∀ i, 0 < a i)
    (hp : ∀ i j, ρ i = ρ j → (Even (a i) ↔ Even (a j))) (hχ : ∀ i, χ i ^ 2 = 1) :
    (∃ i j, Adjacent a ρ i j ∧ χ i = χ j) ∨
    (Alternating a ρ χ ∧ ∃ i, First a ρ i ∧ Even (a i) ∧ χ i = 1) ∨
    (Strong a ρ χ ∧ ∃ i, Gap a ρ i) ∨
    ∀ b, IsCuspidalChain a ρ χ b := by
  by_cases he : ∃ i j, Adjacent a ρ i j ∧ χ i = χ j
  · exact Or.inl he
  have halt : Alternating a ρ χ := fun i j h e => he ⟨i,j,h,e⟩
  right
  by_cases hf : ∃ i, First a ρ i ∧ Even (a i) ∧ χ i = 1
  · exact Or.inl ⟨halt,hf⟩
  have hs : Strong a ρ χ := ⟨halt, fun i h h' =>
    (sq_eq_one_iff.mp (hχ i)).resolve_left (fun e => hf ⟨i,h,h',e⟩)⟩
  right
  by_cases hg : ∃ i, Gap a ρ i
  · exact Or.inl ⟨hs,hg⟩
  exact Or.inr (chain_of_no_gap hd ha hp hs (not_exists.mp hg))

end Langlands.Endoscopy.Packet.JordanOrder
