import Langlands.Endoscopy.Packet.JordanOrder

/-! # The multiplicity-one derivative tests and terminal Jordan chains -/

noncomputable section
namespace Langlands.Endoscopy.Packet.JordanOrder
open scoped Classical

variable {α ι : Type*} (a : ι → ℕ) (ρ : ι → α) (χ : ι → ℂ)

/-- At length greater than two the generator value must agree with every
occurrence of the predecessor, if present, for the derivative to be nonzero. -/
def CanLower (i : ι) : Prop := 2 < a i ∧
  ∀ k, ρ k = ρ i → a k + 2 = a i → χ k = χ i

/-- The predecessor and initial sign requirements of the cuspidal criterion,
used when every pair of base and length has multiplicity at most one. -/
def Reduced : Prop :=
  (∀ i, 2 < a i → ∃ k, ρ k = ρ i ∧ a k + 2 = a i ∧ χ i = -χ k) ∧
  (∀ i, a i = 2 → χ i = -1)

variable {a ρ χ}

theorem derivative_or_reduced (hχ : ∀ i, χ i ^ 2 = 1) :
    (∃ i, CanLower a ρ χ i) ∨ (∃ i, a i = 2 ∧ χ i = 1) ∨ Reduced a ρ χ := by
  by_cases hl : ∃ i, CanLower a ρ χ i
  · exact Or.inl hl
  right
  by_cases hi : ∃ i, a i = 2 ∧ χ i = 1
  · exact Or.inl hi
  right
  refine ⟨?_, fun i he => (sq_eq_one_iff.mp (hχ i)).resolve_left (fun h => hi ⟨i,he,h⟩)⟩
  intro i h
  have hne : ¬∀ k, ρ k = ρ i → a k + 2 = a i → χ k = χ i := fun e => hl ⟨i,h,e⟩
  push Not at hne
  obtain ⟨k,hk,ha,hv⟩ := hne
  exact ⟨k,hk,ha,(sq_eq_sq_iff_eq_or_eq_neg.mp ((hχ i).trans (hχ k).symm)).resolve_left hv.symm⟩

theorem Reduced.no_gap (hr : Reduced a ρ χ) (i : ι) : ¬Gap a ρ i := by
  intro hg
  obtain ⟨k,hk,ha,_⟩ := hr.1 i hg.1
  exact (hg.2 k hk (by omega)).ne ha

theorem Reduced.strong (hr : Reduced a ρ χ) (hd : Distinct a ρ) (ha : ∀ i, 0 < a i)
    (hp : ∀ i j, ρ i = ρ j → (Even (a i) ↔ Even (a j))) (hχ : ∀ i, χ i ^ 2 = 1) :
    Strong a ρ χ := by
  constructor
  · intro i j hij hv
    have hlt := hij.2.1
    have hi := ha i
    have he := hp i j hij.1
    simp only [Nat.even_iff] at he
    obtain ⟨k,hk,hk',hs⟩ := hr.1 j (by omega)
    have hle := hij.2.2 k hk (by omega)
    have : i = k := hd i k (hij.1.trans hk.symm) (by omega)
    subst k
    have hz : χ i = 0 := CharZero.eq_neg_self_iff.mp (hv.trans hs)
    simpa [hz] using hχ i
  · intro i hf he
    apply hr.2 i
    have hi := ha i
    have hle : a i ≤ 2 := by
      by_contra! h
      obtain ⟨k,hk,hk',_⟩ := hr.1 i h
      have := hf k hk
      omega
    rw [Nat.even_iff] at he
    omega

variable [Fintype ι]

theorem Reduced.chains (hr : Reduced a ρ χ) (hd : Distinct a ρ) (ha : ∀ i, 0 < a i)
    (hp : ∀ i j, ρ i = ρ j → (Even (a i) ↔ Even (a j))) (hχ : ∀ i, χ i ^ 2 = 1) :
    ∀ b, IsCuspidalChain a ρ χ b :=
  chain_of_no_gap hd ha hp (hr.strong hd ha hp hχ) hr.no_gap

theorem reduced_of_chains (hs : ∀ b, IsCuspidalChain a ρ χ b) (hχ : ∀ i, χ i ^ 2 = 1) :
    Reduced a ρ χ := by
  constructor
  · intro i hi
    obtain ⟨t,f,hv,h⟩ := hs (ρ i)
    obtain ⟨j,hj⟩ := f.surjective ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    have he : (f j).val = i := congrArg Subtype.val hj
    have hj' : 0 < j.val := by
      rw [← he] at hi
      rcases h with ho | ⟨he',_⟩
      · rw [ho] at hi; omega
      · rw [he'] at hi; omega
    let k : Fin t := ⟨j.val - 1,by omega⟩
    have hk : k.val + 1 = j.val := Nat.sub_add_cancel hj'
    refine ⟨f k,(Finset.mem_filter.mp (f k).property).2,?_,?_⟩
    · rw [← congrArg a he]
      rcases h with ho | ⟨he',_⟩
      · rw [ho,ho]; omega
      · rw [he',he']; omega
    · rw [← congrArg χ he]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp ((hχ _).trans (hχ _).symm)).resolve_left (hv k j hk).symm
  · intro i hi
    obtain ⟨t,f,_,h⟩ := hs (ρ i)
    obtain ⟨j,hj⟩ := f.surjective ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    have he : (f j).val = i := congrArg Subtype.val hj
    rw [← he] at hi ⊢
    rcases h with ho | ⟨he',hz⟩
    · rw [ho] at hi; omega
    · rw [he'] at hi; exact hz j (by omega)

end Langlands.Endoscopy.Packet.JordanOrder
