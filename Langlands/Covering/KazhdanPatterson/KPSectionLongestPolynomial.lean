import Langlands.Group.GL.PositiveIntertwiningSpherical

/-! # The polynomial for isolating the longest permutation -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.Longest

open GeneralLinear

variable {n : ℕ}
local notation "W" => Equiv.Perm (Fin n)
local notation "L" => permutationInversionCount n

/-- Index pairs for the longest permutation. -/
def pairs (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun x => x.1 < x.2

@[simp] theorem mem_pairs {x : Fin n × Fin n} : x ∈ pairs n ↔ x.1 < x.2 := by
  simp [pairs]

theorem length_le_rev (w : W) : L w ≤ L Fin.revPerm := by
  rw [permutationInversionCount_eq_card, permutationInversionCount_eq_card]
  apply Finset.card_le_card
  simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.revPerm_apply, Fin.rev_lt_rev]
  exact fun _ hx => ⟨hx.1, hx.1⟩

theorem shorter_bound {p w u : W} {i j : Fin n} (hij : i.val + 1 = j.val)
    (hb : L w⁻¹ ≤ L (Fin.revPerm * p)) (hu : L u⁻¹ < L w⁻¹) :
    L u⁻¹ ≤ L (Fin.revPerm * (p * simpleReflection i j)) := by
  rw [← mul_assoc]
  let v := Fin.revPerm * p
  change L u⁻¹ ≤ L (v * simpleReflection i j)
  have h : i < j := by omega
  rcases lt_or_gt_of_ne (v.injective.ne h.ne) with hv | hv
  · have hs : (v * simpleReflection i j) j < (v * simpleReflection i j) i := by
      simpa [simpleReflection] using hv
    have he := permutationInversionCount_mul_simpleReflection hij hs
    simp only [mul_assoc, simpleReflection, Equiv.swap_mul_self, mul_one] at he
    change L w⁻¹ ≤ L v at hb
    change L v + 1 = L (v * simpleReflection i j) at he
    omega
  rw [← permutationInversionCount_mul_simpleReflection hij hv] at hb
  omega

/-- The numerator after the divided differences. Inversions of the parameter
permutation retain the ordinary Vandermonde factors. -/
def product (q : ℂ) (z : Fin n → ℂ) (p : W) : ℂ :=
  ∏ x ∈ pairs n, if p⁻¹ x.1 < p⁻¹ x.2 then q * z x.2 - z x.1 else z x.2 - z x.1

theorem product_swap (q : ℂ) (z : Fin n → ℂ) (p : W) {i j : Fin n}
    (hij : i.val + 1 = j.val) (hp : p i < p j) :
    (z (p j) - z (p i)) * product q z p =
      (q * z (p j) - z (p i)) * product q z (p * simpleReflection i j) := by
  have hh : i < j := by omega
  have hm : (p i, p j) ∈ pairs n := mem_pairs.mpr hp
  unfold product
  rw [← Finset.mul_prod_erase _ _ hm, ← Finset.mul_prod_erase _
    (fun x : Fin n × Fin n => if (p * simpleReflection i j)⁻¹ x.1 <
      (p * simpleReflection i j)⁻¹ x.2 then q * z x.2 - z x.1 else z x.2 - z x.1) hm]
  have h : (p * simpleReflection i j)⁻¹ (p i) = j := by simp [simpleReflection]
  have h' : (p * simpleReflection i j)⁻¹ (p j) = i := by simp [simpleReflection]
  rw [ite_eq_left (show p⁻¹ (p i) < p⁻¹ (p j) by simpa using hh),
    ite_eq_right (show ¬ (p * simpleReflection i j)⁻¹ (p i) < (p * simpleReflection i j)⁻¹ (p j) by
      rw [h, h']; exact hh.not_gt), mul_left_comm]
  congr 2
  apply Finset.prod_congr rfl
  rintro ⟨a,b⟩ hx
  obtain ⟨hne,hm'⟩ := Finset.mem_erase.mp hx
  have hab : a < b := mem_pairs.mp hm'
  have hn : (p⁻¹ a,p⁻¹ b) ∉ reversedPairs (simpleReflection i j) := by
    rw [mem_reversedPairs_simpleReflection hij]
    simp only [Equiv.Perm.inv_eq_iff_eq]
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact hne rfl
    · exact hp.not_gt hab
  have hne' : p⁻¹ a ≠ p⁻¹ b := (p⁻¹).injective.ne hab.ne
  have he : p⁻¹ a < p⁻¹ b ↔ (p * simpleReflection i j)⁻¹ a < (p * simpleReflection i j)⁻¹ b := by
    rw [mul_inv_rev, simpleReflection, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have hne'' := (simpleReflection i j).injective.ne hne'
    rw [mem_reversedPairs] at hn
    change p⁻¹ a < p⁻¹ b ↔ simpleReflection i j (p⁻¹ a) < simpleReflection i j (p⁻¹ b)
    constructor
    · intro h1
      by_contra! h2
      exact hn ⟨hne', iff_of_true h1 (lt_of_le_of_ne h2 hne''.symm)⟩
    · intro h1
      by_contra h2
      exact hn ⟨hne', iff_of_false h2 h1.not_gt⟩
  simp only [he]

/-- The polynomial evaluated on the permutation orbit of the tuple. -/
def mask (z : Fin n → ℂ) (p : W) : ℂ :=
  ∏ x ∈ pairs n, (z (p x.2.rev) - z x.1)

theorem mask_eq (q : ℂ) (z : Fin n → ℂ) (p : W) :
    mask z p = if (1 : W)⁻¹ = Fin.revPerm * p then product q z p else 0 := by
  split_ifs with h
  · have hp : p = Fin.revPerm := by
      apply Equiv.ext
      intro i
      have hi := DFunLike.congr_fun h i
      simpa using congrArg Fin.rev hi.symm
    rw [hp, mask, product]
    apply Finset.prod_congr rfl
    rintro ⟨a,b⟩ hx
    have hab : a < b := mem_pairs.mp hx
    simp [Fin.rev_lt_rev, hab.not_gt]
  have hlt : ∃ i : Fin n, p i.rev < i := by
    by_contra! he
    have hsum : ∑ i : Fin n, i.val = ∑ i : Fin n, (p i.rev).val := by
      exact (Equiv.sum_comp (p * Fin.revPerm) Fin.val).symm
    have heq (i : Fin n) : i = p i.rev := by
      apply Fin.ext
      exact (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
        (f := fun j : Fin n => j.val) (g := fun j : Fin n => (p j.rev).val)
        (fun j _ => he j)).mp hsum i (Finset.mem_univ _)
    apply h
    apply Equiv.ext
    intro i
    simpa using congrArg Fin.rev (heq i.rev)
  obtain ⟨i,hi⟩ := hlt
  exact Finset.prod_eq_zero (show (p i.rev, i) ∈ pairs n from mem_pairs.mpr hi) (sub_self _)

/-- The value at a recursion node, apart from the common monomial. -/
def value (q : ℂ) (z : Fin n → ℂ) (p w : W) : ℂ :=
  if w⁻¹ = Fin.revPerm * p then product q z p else 0

theorem value_step (q : ℂ) (z : Fin n → ℂ) (p w : W) {i j : Fin n}
    (hij : i.val + 1 = j.val) (hd : w⁻¹ j < w⁻¹ i) (hb : L w⁻¹ ≤ L (Fin.revPerm * p)) :
    (z (p j) - z (p i)) * value q z p w =
      (q * z (p j) - z (p i)) * value q z (p * simpleReflection i j) (simpleReflection i j * w) -
      (q - 1) * z (p j) * value q z p (simpleReflection i j * w) := by
  have hs : (simpleReflection i j * w)⁻¹ = w⁻¹ * simpleReflection i j := by
    rw [mul_inv_rev, simpleReflection, Equiv.swap_inv]
  have hlt : L (w⁻¹ * simpleReflection i j) < L (Fin.revPerm * p) := by
    have := permutationInversionCount_mul_simpleReflection hij hd
    omega
  unfold value
  rw [hs, ite_eq_right (ne_of_apply_ne L hlt.ne), mul_zero, sub_zero,
    ← mul_assoc Fin.revPerm p]
  simp only [mul_left_inj]
  split_ifs with he
  · rw [he] at hd
    exact product_swap q z p hij (Fin.rev_lt_rev.mp hd)
  · simp

end Langlands.KazhdanPatterson.Longest
