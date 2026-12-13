import Langlands.BaseChange.Unitary.SimilitudeIwahoriMonomial

/-! # Entry orders for Iwahori root subgroups -/

noncomputable section

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open scoped WithZero

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- The integer measures the order at an entry together with the ordering of its
row and column. Its sign determines whether the entry meets the Iwahori bound. -/
def entryScore (k : ℤ) (i j : Fin n) : ℤ :=
  ((n : ℤ) + 1) * k + (j.val : ℤ) - (i.val : ℤ)

theorem iwahoriOrder_le_iff_score_nonneg (k : ℤ) (i j : Fin n) :
    iwahoriOrder i j ≤ k ↔ 0 ≤ entryScore k i j := by
  have hi : (i.val : ℤ) < (n : ℤ) := by exact_mod_cast i.isLt
  have hj : (j.val : ℤ) < (n : ℤ) := by exact_mod_cast j.isLt
  have hi₀ : 0 ≤ (i.val : ℤ) := by omega
  have hj₀ : 0 ≤ (j.val : ℤ) := by omega
  have hn : 0 ≤ (n : ℤ) + 1 := by omega
  by_cases hk : 1 ≤ k
  · have h := mul_le_mul_of_nonneg_left hk hn
    rw [mul_one] at h
    have hs : 0 ≤ entryScore k i j := by unfold entryScore; omega
    cases lt_or_ge j i with
    | inl hji => simp [iwahoriOrder, hji, hk, hs]
    | inr hij => simp [iwahoriOrder, not_lt.mpr hij, (by omega : 0 ≤ k), hs]
  · rcases lt_or_eq_of_le (by omega : k ≤ 0) with hk' | rfl
    · have h := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hn
      rw [mul_neg_one] at h
      have hs : ¬ 0 ≤ entryScore k i j := by unfold entryScore; omega
      cases lt_or_ge j i with
      | inl hji => simp [iwahoriOrder, hji, hk, hs]
      | inr hij => simp [iwahoriOrder, not_lt.mpr hij, not_le.mpr hk', hs]
    · by_cases h : j < i
      · have ht : (j.val : ℤ) < (i.val : ℤ) := by exact_mod_cast h
        have hs : ¬ 0 ≤ entryScore 0 i j := by unfold entryScore; simp; omega
        simp [iwahoriOrder, h, hs]
      · simp [iwahoriOrder, h, entryScore, not_lt.mp h]

/-- The score after a monomial conjugation of an entry of order `k`. -/
def monomialScore (p : C.unitary.W → Equiv.Perm (Fin n)) (e : C.unitary.W → Fin n → ℤ)
    (w : C.unitary.W) (k : ℤ) (i j : Fin n) : ℤ :=
  entryScore (k + e w i - e w j) (p w i) (p w j)

theorem monomialOrder_le_iff_score_nonneg (p : C.unitary.W → Equiv.Perm (Fin n))
    (e : C.unitary.W → Fin n → ℤ) (w : C.unitary.W) (k : ℤ) (i j : Fin n) :
    C.monomialOrder p e w i j ≤ k ↔ 0 ≤ C.monomialScore p e w k i j := by
  rw [monomialScore, ← iwahoriOrder_le_iff_score_nonneg, monomialOrder]
  omega

theorem monomialScore_reverse (p : C.unitary.W → Equiv.Perm (Fin n))
    (e : C.unitary.W → Fin n → ℤ) (w : C.unitary.W) (k : ℤ) (i j : Fin n) :
    C.monomialScore p e w (-k) j i = -C.monomialScore p e w k i j := by
  unfold monomialScore entryScore
  ring

theorem monomialScore_add (p : C.unitary.W → Equiv.Perm (Fin n))
    (e : C.unitary.W → Fin n → ℤ) (w : C.unitary.W) (k l : ℤ) (i j h : Fin n) :
    C.monomialScore p e w (k + l) i h =
      C.monomialScore p e w k i j + C.monomialScore p e w l j h := by
  unfold monomialScore entryScore
  ring

theorem monomialScore_mirror {p : C.unitary.W → Equiv.Perm (Fin n)}
    {e : C.unitary.W → Fin n → ℤ} (hp : C.IsMirrorFamily p) (he : C.IsMirrorExponent e)
    (w : C.unitary.W) (k : ℤ) (i j : Fin n) :
    C.monomialScore p e (C.unitary.bar w) k j.rev i.rev = C.monomialScore p e w k i j := by
  unfold monomialScore entryScore
  rw [he, he, hp, hp]
  simp only [Fin.rev_rev, Fin.val_rev]
  have harg : k + -e w j - -e w i = k + e w i - e w j := by omega
  rw [harg]
  have hi := (p w i).isLt
  have hj := (p w j).isLt
  omega

theorem monomialScore_mul (p q : C.unitary.W → Equiv.Perm (Fin n))
    (e f : C.unitary.W → Fin n → ℤ) (w : C.unitary.W) (k : ℤ) (i j : Fin n) :
    C.monomialScore (p * q) (fun w i => e w (q w i) + f w i) w k i j =
      C.monomialScore p e w (k + f w i - f w j) (q w i) (q w j) := by
  simp only [monomialScore, Pi.mul_apply, Equiv.Perm.mul_apply]
  congr 1
  omega

/-- A root piece can be conjugated into the Iwahori if its nonzero
off-diagonal entries have nonnegative scores at their given orders. -/
theorem monomial_conj_mem_iwahori_of_support [IsTopologicalRing S] [T2Space S] [NeZero n]
    (π : Sˣ) (hπ : ∀ w, (C.unitary.localData w).discreteValuation (C.scalar (π : S) w) =
      WithZero.exp (-1 : ℤ)) {a g : C.G}
    {p : C.unitary.W → Equiv.Perm (Fin n)} {e : C.unitary.W → Fin n → ℤ}
    (ha : C.toPi a = C.monomialPi π p e) (hg : g ∈ C.iwahori)
    (k : C.unitary.W → Fin n → Fin n → ℤ)
    (h : ∀ w i j, i ≠ j → (C.toPi g w).val i j ≠ 0 →
      (C.unitary.localData w).discreteValuation ((C.toPi g w).val i j) ≤ WithZero.exp (-k w i j)
        ∧ 0 ≤ C.monomialScore p e w (k w i j) i j) :
    a * g * a⁻¹ ∈ C.iwahori := by
  apply (C.monomial_conj_mem_iwahori_iff π hπ ha hg).mpr
  intro w i j
  by_cases hij : i = j
  · subst j
    have hdiag := (C.mem_iwahori_iff_bounds g).mp hg |>.1 w i i
    simpa [monomialOrder, iwahoriOrder] using hdiag
  · by_cases hz : (C.toPi g w).val i j = 0
    · simp [hz]
    · obtain ⟨hb, hs⟩ := h w i j hij hz
      exact hb.trans (WithZero.exp_le_exp.mpr
        (neg_le_neg ((C.monomialOrder_le_iff_score_nonneg p e w _ i j).mpr hs)))

end Langlands.BaseChange.Unitary.SimilitudeModel
