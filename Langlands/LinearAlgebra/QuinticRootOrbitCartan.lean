import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.LinearAlgebra.RootSystem.Hom
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-! # Cartan matrix of a sum-zero quintic root orbit -/

universe u v w

open scoped BigOperators

namespace Langlands.LinearAlgebra

variable {J : Type u} {M : Type v} {N : Type w} [Finite J]
  [AddCommGroup M] [AddCommGroup N]

private theorem pairing_bounds (P : RootDatum J M N) [P.IsReduced]
    (hsym : ∀ i j, P.pairing i j = P.pairing j i) (i j : J) :
    -2 ≤ P.pairing i j ∧ P.pairing i j ≤ 2 := by
  have h := P.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed i j
  have hval (a b : J) : P.pairingIn ℤ a b = P.pairing a b := P.algebraMap_pairingIn ℤ a b
  rw [hval i j, hval j i, ← hsym i j] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  omega

/-- A sum-zero orbit of five coroots in a symmetric reduced root datum contains a chain
with Cartan matrix `A₄`, in the cyclic order or the order obtained by stepping by two. -/
theorem quinticRootOrbit_cartanA4 (P : RootDatum J M N) [P.IsReduced]
    [Module.IsTorsionFree ℤ M]
    (hsym : ∀ i j, P.pairing i j = P.pairing j i) (σ : P.Aut)
    (r : ZMod 5 → J) (hr : ∀ i, σ.indexEquiv (r i) = r (i + 1))
    (hzero : ∑ i : ZMod 5, P.coroot (r i) = 0) :
    ∃ s : ZMod 5, (s = 1 ∨ s = 2) ∧
      ∀ i j : Fin 4, P.pairing (r (s * (i.val : ZMod 5))) (r (s * (j.val : ZMod 5))) =
        CartanMatrix.A 4 i j := by
  let B (i j : ZMod 5) := P.pairing (r i) (r j)
  let a := B 0 1
  let b := B 0 2
  have hstep (i j : ZMod 5) : B (i + 1) (j + 1) = B i j := by
    change P.pairing (r (i + 1)) (r (j + 1)) = _
    rw [← hr i, ← hr j, RootPairing.Hom.pairing σ.toHom]
  have hshift (t i j : ZMod 5) : B (i + t) (j + t) = B i j := by
    have hh (n : ℕ) : B (i + n) (j + n) = B i j := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ, ← add_assoc, ← add_assoc, hstep, ih]
    simpa only [ZMod.natCast_zmod_val] using hh t.val
  have hrow (i j : ZMod 5) : B i j = B 0 (j - i) := by
    simpa only [zero_add, sub_add_cancel] using hshift i 0 (j - i)
  have hdiag : B 0 0 = 2 := P.pairing_same _
  have hback (i : ZMod 5) : B 0 (-i) = B 0 i := by
    have he : B i 0 = B 0 (-i) := by
      simpa only [zero_add, neg_add_cancel] using hshift i 0 (-i)
    exact he.symm.trans (hsym (r i) (r 0))
  have h3 : B 0 3 = b := (show (3 : ZMod 5) = -2 by decide) ▸ hback 2
  have h4 : B 0 4 = a := (show (4 : ZMod 5) = -1 by decide) ▸ hback 1
  have hsum : 2 + a + b + b + a = 0 := by
    have hh := congrArg (P.toLinearMap (P.root (r 0))) hzero
    simp only [map_sum, map_zero, RootPairing.root_coroot_eq_pairing] at hh
    change (∑ i : ZMod 5, B 0 i) = 0 at hh
    rw [← (ZMod.finEquiv 5).toEquiv.sum_comp] at hh
    change (∑ i : Fin 5, B 0 ((ZMod.finEquiv 5) i)) = 0 at hh
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hh
    change B 0 0 + (B 0 1 + (B 0 2 + (B 0 3 + B 0 4))) = 0 at hh
    rw [hdiag, h3, h4] at hh
    change 2 + (a + (b + (b + a))) = 0 at hh
    omega
  have hab1 : a ≠ -2 := by
    intro hh
    have hneg : P.root (r 0) = -P.root (r 1) :=
      (P.pairing_neg_two_neg_two_iff (i := r 0) (j := r 1)).mp
        ⟨hh, (hsym (r 0) (r 1)).symm.trans hh⟩
    have h12 : B 1 2 = a := hstep 0 1
    have he : b = -B 1 2 := by
      change P.toLinearMap (P.root (r 0)) (P.coroot (r 2)) =
        -P.toLinearMap (P.root (r 1)) (P.coroot (r 2))
      rw [hneg, map_neg, LinearMap.neg_apply]
    omega
  have hab2 : b ≠ -2 := by
    intro hh
    have hneg : P.root (r 0) = -P.root (r 2) :=
      (P.pairing_neg_two_neg_two_iff (i := r 0) (j := r 2)).mp
        ⟨hh, (hsym (r 0) (r 2)).symm.trans hh⟩
    have h24 : B 2 4 = b := hshift 2 0 2
    have he : B 0 4 = -B 2 4 := by
      change P.toLinearMap (P.root (r 0)) (P.coroot (r 4)) =
        -P.toLinearMap (P.root (r 2)) (P.coroot (r 4))
      rw [hneg, map_neg, LinearMap.neg_apply]
    omega
  have ha := pairing_bounds P hsym (r 0) (r 1)
  have hb := pairing_bounds P hsym (r 0) (r 2)
  have hc : (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = -1) := by
    change -2 ≤ a ∧ a ≤ 2 at ha
    change -2 ≤ b ∧ b ≤ 2 at hb
    omega
  let index (t : ZMod 5) : Fin 5 := ⟨t.val, ZMod.val_lt t⟩
  have hcart (s : ZMod 5)
      (h : ∀ i j : Fin 4, CartanMatrix.A 4 i j =
        ![2, a, b, b, a] (index (s * (j.val : ZMod 5) - s * (i.val : ZMod 5)))) :
      ∀ i j : Fin 4, B (s * i.val) (s * j.val) = CartanMatrix.A 4 i j := by
    intro i j
    rw [hrow, h]
    generalize s * (j.val : ZMod 5) - s * (i.val : ZMod 5) = t
    have ht : ∀ t : ZMod 5, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by decide
    rcases ht t with rfl | rfl | rfl | rfl | rfl
    exacts [hdiag, rfl, rfl, h3, h4]
  rcases hc with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · refine ⟨1, Or.inl rfl, hcart 1 ?_⟩
    rw [ha, hb]
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  · refine ⟨2, Or.inr rfl, hcart 2 ?_⟩
    rw [ha, hb]
    intro i j
    fin_cases i <;> fin_cases j <;> decide

end Langlands.LinearAlgebra
