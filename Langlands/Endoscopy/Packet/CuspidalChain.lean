import Langlands.Endoscopy.Packet.FiberPairs

/-! # The sign of consecutive Jordan blocks with alternating character values -/

noncomputable section
namespace Langlands.Endoscopy.Packet
open Parameter.DualPairs
open scoped Classical

variable {α ι : Type*} [Fintype ι] {a : ι → ℕ} {ρ : ι → α} {χ : ι → ℂ} {b : α}

/-- The lengths over a fixed base are 1, 3, … or 2, 4, … and consecutive generator
values differ. For even lengths the first value is −1. -/
def IsCuspidalChain (a : ι → ℕ) (ρ : ι → α) (χ : ι → ℂ) (b : α) : Prop :=
  ∃ (t : ℕ) (f : Fin t ≃ ↥(blockFiber ρ b)),
    (∀ j k, j.val + 1 = k.val → χ (f j) ≠ χ (f k)) ∧
    ((∀ j, a (f j) = 2 * j.val + 1) ∨
      ((∀ j, a (f j) = 2 * (j.val + 1)) ∧ (∀ j, j.val = 0 → χ (f j) = -1)))

private theorem odd_chain_even (t : ℕ) : Even ((∑ j : Fin t, j.val) + t / 2) := by
  rw [Nat.even_iff]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

private theorem alternating {t : ℕ} (u : Fin t → ℂ) (hu : ∀ j, u j ^ 2 = 1)
    (h : ∀ j k : Fin t, j.val + 1 = k.val → u j ≠ u k)
    (hz : ∀ j : Fin t, j.val = 0 → u j = -1) (j : Fin t) : u j = (-1) ^ (j.val + 1) := by
  obtain ⟨i,hi⟩ := j
  induction i with
  | zero => exact (hz _ rfl).trans (pow_one _).symm
  | succ i ih =>
    have hi' : i < t := by omega
    have he : u ⟨i+1,hi⟩ = -u ⟨i,hi'⟩ :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp ((hu _).trans (hu _).symm)).resolve_left
        (h ⟨i,hi'⟩ ⟨i+1,hi⟩ rfl).symm
    rw [he, ih hi']
    simp only [pow_succ, mul_neg, mul_one]

theorem IsCuspidalChain.sign (h : IsCuspidalChain a ρ χ b) (hs : ∀ i, χ i ^ 2 = 1) :
    (-1 : ℂ) ^ fiberPairs a ρ b = ∏ i ∈ blockFiber ρ b, if Even (a i) then χ i else 1 := by
  obtain ⟨t,f,hd,ha⟩ := h
  rw [fiberPairs, ← Finset.sum_coe_sort, ← Finset.prod_coe_sort, ← Equiv.sum_comp f,
    ← Equiv.prod_comp f]
  rcases ha with ho | ⟨he,hz⟩
  · have hi (i : ι) (h : i ∈ blockFiber ρ b) : ¬Even (a i) := by
      obtain ⟨j,hj⟩ := f.surjective ⟨i,h⟩
      have hx := ho j
      rw [hj] at hx
      change a i = _ at hx
      rw [hx, Nat.even_iff]
      omega
    have hc : (blockFiber ρ b).card = t := by simpa using (Fintype.card_congr f).symm
    rw [Finset.filter_true_of_mem hi, hc]
    have ho' (j : Fin t) : a (f j) / 2 = j.val := by have := ho j; omega
    simp only [ho', (odd_chain_even t).neg_one_pow]
    exact (Finset.prod_eq_one fun j _ => ite_eq_right (hi (f j) (f j).property)).symm
  · have hi (i : ι) (h : i ∈ blockFiber ρ b) : Even (a i) := by
      obtain ⟨j,hj⟩ := f.surjective ⟨i,h⟩
      have hx := he j
      rw [hj] at hx
      change a i = _ at hx
      exact ⟨_,hx.trans (two_mul _)⟩
    rw [Finset.filter_eq_empty_iff.mpr (fun i h => not_not.mpr (hi i h)), Finset.card_empty,
      Nat.zero_div, add_zero, ← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro j _
    have hx : a (f j) / 2 = j.val + 1 := by have := he j; omega
    rw [ite_eq_left (hi (f j) (f j).property), hx]
    exact (alternating (fun k => χ (f k)) (fun k => hs _) hd hz j).symm

variable {D : α → α} (S : ∀ i, WeightString D (a i))

theorem cuspidal_sign (ρ : ι → α) (hD : Function.Involutive D) (hf : ∀ i, D (ρ i) = ρ i)
    (hm : ∀ i, ¬Even (a i) → (S i).middle = {ρ i}) (χ : ι → ℂ) (hs : ∀ i, χ i ^ 2 = 1)
    (h : ∀ b ∈ Finset.univ.image ρ, IsCuspidalChain a ρ χ b) :
    (-1 : ℂ) ^ pairCount D (∑ i, (S i).classes) = ∏ i with Even (a i), χ i := by
  have ht (i : ι) (_ : i ∈ Finset.univ) : ρ i ∈ Finset.univ.image ρ := Finset.mem_image_of_mem ρ (by simp)
  rw [pairCount_fibers S ρ hD hf hm, ← Finset.prod_pow_eq_pow_sum, Finset.prod_filter,
    ← Finset.prod_fiberwise_of_maps_to ht (fun i => if Even (a i) then χ i else 1)]
  exact Finset.prod_congr rfl fun b hb => (h b hb).sign hs

end Langlands.Endoscopy.Packet
