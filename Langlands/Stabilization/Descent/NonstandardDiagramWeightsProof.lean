import Langlands.Stabilization.Descent.NonstandardDiagramWeights
import Langlands.LinearAlgebra.SimpleReflectionWords
import Langlands.Endoscopy.Weighted.DiagramIsogenyProof

/-! # The positive root sum bounds the directed edge weights -/

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.Nonstandard Endoscopy.Weighted _root_.Langlands.LinearAlgebra Finset
open scoped Classical

namespace Bound

variable {F : Type} [Field F] {A B : Pinned F}

private theorem offdiag {i j : Vertex B} (h : i ≠ j) :
    B.datum.datum.pairing i.val j.val ≤ 0 := by
  rw [← B.datum.datum.algebraMap_pairingIn ℤ, Algebra.algebraMap_self_apply]
  exact B.datum.base.pairingIn_le_zero_of_ne (fun e => h (Subtype.ext e)) i.property j.property

theorem Adjacent.symm {i j : Vertex B} (e : Adjacent i j) : Adjacent j i :=
  ⟨e.1.symm, fun h => e.2 (B.datum.datum.pairing_eq_zero_iff.mpr h)⟩

private theorem Adjacent.strict {i j : Vertex B} (e : Adjacent i j) :
    0 < -B.datum.datum.pairing i.val j.val :=
  neg_pos.mpr (lt_of_le_of_ne (offdiag e.1) e.2)

private theorem coefficients (B : Pinned F) :
    ∃ h : Vertex B → ℕ, ∀ i : Vertex B, ∑ j : Vertex B,
      (h j : ℤ) * B.datum.datum.pairing j.val i.val = 2 := by
  let := Fintype.ofFinite B.datum.I
  let P := B.datum.datum
  let s := DominantTriangular.positiveCone P B.datum.base
  have hs : (∑ᶠ (k : B.datum.I) (_ : P.root k ∈ s), P.root k) ∈ s := by
    rw [finsum_eq_sum_of_fintype]
    apply sum_mem
    intro k _
    rw [finsum_eq_if]
    split
    · assumption
    · exact s.zero_mem
  obtain ⟨h, hh⟩ := AddSubmonoid.mem_closure_range_iff_of_fintype.mp hs
  refine ⟨h, fun i => ?_⟩
  have e := WeylCharacter.pairing_sum_positiveRoots_eq_two B.datum.base i
  rw [hh, map_sum, LinearMap.sum_apply] at e
  simpa only [P, map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, RootPairing.root_coroot_eq_pairing]
    using e

private theorem diagonal {h : Vertex B → ℕ} (i : Vertex B)
    (c : ∑ j : Vertex B, (h j : ℤ) * B.datum.datum.pairing j.val i.val = 2) :
    (∑ j ∈ univ.erase i, -B.datum.datum.pairing j.val i.val * (h j : ℤ)) = 2 * h i - 2 := by
  rw [sum_erase_eq_sub (mem_univ i), RootPairing.pairing_same]
  have e : ∑ j : Vertex B, -B.datum.datum.pairing j.val i.val * (h j : ℤ) = -2 := by
    simp only [mul_comm _ (h _ : ℤ), mul_neg, sum_neg_distrib, c]
  rw [e]
  ring

private theorem increasing {a b c d : ℤ} {x y : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hxy : x < y)
    (hc : x * c = y * a) (hd : y * d = x * b) (lt : (a : ℚ) * b < 4) :
    ((a : ℚ) * b = 2 ∧ y = 2 * x) ∨ ((a : ℚ) * b = 3 ∧ y = 3 * x) := by
  have hy := hx.trans hxy
  have ac : a < c := by
    have h := (mul_lt_mul_iff_right₀ hx).mp ((mul_lt_mul_of_pos_right hxy
      (show (0 : ℚ) < a by exact_mod_cast ha)).trans_eq hc.symm)
    exact_mod_cast h
  have dpos : 0 < d := by
    have h := (mul_pos_iff_of_pos_left hy).mp (hd.symm ▸ mul_pos hx
      (show (0 : ℚ) < b by exact_mod_cast hb) : 0 < y * (d : ℚ))
    exact_mod_cast h
  have db : d < b := by
    have h := (mul_lt_mul_iff_right₀ hy).mp (hd.trans_lt (mul_lt_mul_of_pos_right hxy
      (show (0 : ℚ) < b by exact_mod_cast hb)))
    exact_mod_cast h
  have eq : c * d = a * b := by
    have e : (c : ℚ) * d = (a : ℚ) * b := by
      apply mul_left_cancel₀ hx.ne'
      linear_combination (d : ℚ) * hc + (a : ℚ) * hd
    exact_mod_cast e
  have lt' : a * b < 4 := by exact_mod_cast lt
  have a1 : a = 1 := by nlinarith
  have d1 : d = 1 := by nlinarith
  rw [a1, d1, one_mul, mul_one] at eq
  rw [a1, Int.cast_one] at hc ⊢
  rw [one_mul]
  rw [mul_one, eq, mul_comm] at hc
  rcases (show b = 2 ∨ b = 3 by rw [a1, one_mul] at lt'; omega) with rfl | rfl <;>
    norm_num at hc ⊢ <;> exact hc.symm

variable (T : Triple A B)

theorem pairing (i j : B.datum.I) :
    T.b i * (A.datum.datum.pairing (T.τ i) (T.τ j) : ℚ) =
      T.b j * (B.datum.datum.pairing i j : ℚ) := by
  have e := T.j.transpose (ratMap B.datum.X (B.datum.datum.root i))
    (ratMap A.datum.Y (A.datum.datum.coroot (T.τ j)))
  rw [(T.roots i).2, T.coroots, map_smul, LinearMap.smul_apply, map_smul,
    DiagramIsogeny.pairing_ratMap, DiagramIsogeny.pairing_ratMap, smul_eq_mul, smul_eq_mul] at e
  simpa only [RootPairing.root_coroot_eq_pairing] using e

private theorem weights {h : Vertex B → ℕ} (hp : ∀ i, 0 < h i)
    (c : ∀ i : Vertex B, ∑ j : Vertex B, (h j : ℤ) * B.datum.datum.pairing j.val i.val = 2) :
    DiagramWeights T (weight h) := by
  have pos (i) : (0 : ℚ) < h i := by exact_mod_cast hp i
  have nn (i j) : 0 ≤ weight h i j := by
    unfold weight
    split
    · exact le_rfl
    next ne =>
      have p : 0 ≤ -(B.datum.datum.pairing j.val i.val : ℚ) := by
        exact neg_nonneg.mpr (by exact_mod_cast offdiag (Ne.symm ne))
      exact div_nonneg (mul_nonneg p (pos j).le) (pos i).le
  have total (i) : ∑ j, weight h i j < 2 := by
    rw [← add_sum_erase _ _ (mem_univ i), show weight h i i = 0 by simp [weight], zero_add]
    have e : (∑ j ∈ univ.erase i, weight h i j) =
        (∑ j ∈ univ.erase i, -(B.datum.datum.pairing j.val i.val : ℚ) * h j) / h i := by
      rw [sum_div]
      exact sum_congr rfl fun j hj => ite_eq_right (mem_erase.mp hj).1.symm
    rw [e, div_lt_iff₀ (pos i)]
    have d := congrArg (Int.cast : ℤ → ℚ) (diagonal i (c i))
    push_cast at d
    linarith
  have prod (i j) (e : Adjacent i j) : weight h i j * weight h j i =
      ((-B.datum.datum.pairing i.val j.val : ℤ) : ℚ) * (-B.datum.datum.pairing j.val i.val : ℤ) := by
    rw [weight, weight, ite_eq_right e.1, ite_eq_right e.1.symm, Int.cast_neg, Int.cast_neg]
    have pi := (pos i).ne'
    have pj := (pos j).ne'
    field_simp
  refine ⟨nn, total, ?_, ?_⟩
  · intro i j e
    rw [prod i j e]
    exact_mod_cast Int.add_one_le_of_lt (mul_pos e.strict e.symm.strict)
  · intro i j e lt
    have bound (u v) : weight h u v < 2 :=
      lt_of_le_of_lt (single_le_sum (fun j _ => nn u j) (mem_univ v)) (total u)
    have l : weight h i j * weight h j i < 4 := by
      have := mul_le_mul_of_nonneg_right (bound i j).le (nn j i)
      nlinarith [bound j i]
    rw [prod i j e] at l ⊢
    exact increasing (c := -A.datum.datum.pairing (T.τ i.val) (T.τ j.val))
      (d := -A.datum.datum.pairing (T.τ j.val) (T.τ i.val)) e.strict e.symm.strict
      (T.roots i.val).1 lt (by simp only [Int.cast_neg, mul_neg, pairing T])
      (by simp only [Int.cast_neg, mul_neg, pairing T]) l

end Bound

open Langlands.Stabilization.Descent.Nonstandard.Bound

theorem nonstandardDiagramWeights : NonstandardDiagramWeightsStatement := by
  intro F _ A B T
  obtain ⟨h, c⟩ := coefficients B
  have hp (i) : 0 < h i := by
    have n : 0 ≤ ∑ j ∈ univ.erase i, -B.datum.datum.pairing j.val i.val * (h j : ℤ) :=
      sum_nonneg fun _ hj => mul_nonneg (neg_nonneg.mpr (offdiag (mem_erase.mp hj).1))
        (Int.natCast_nonneg _)
    rw [diagonal i (c i)] at n
    omega
  exact ⟨pairing T, h, hp, c, weights T hp c⟩

end Langlands.Stabilization.Descent.Nonstandard
