import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Index

/-! # Norm-one vectors in finite Hermitian spaces -/

noncomputable section

open Function Module
open scoped BigOperators Classical

set_option autoImplicit false

namespace Langlands.GroupScheme.FiniteHermitian

variable (K L : Type*) [Field K] [Field L] [Algebra K L] [Finite K] [Finite L]

/-- The value of the standard diagonal Hermitian form on a vector paired
with itself, written as the sum of its coordinate field norms. -/
def diagonalNorm {n : ℕ} (x : Fin n → L) : K :=
  ∑ i, Algebra.norm K (x i)

/-- The vectors of Hermitian norm one in the standard diagonal space. -/
abbrev NormOneVectors (n : ℕ) :=
  {x : Fin n → L // diagonalNorm K L x = 1}

private theorem card_normKer (hKL : finrank K L = 2) :
    Nat.card (Units.map (Algebra.norm K (S := L))).ker = Nat.card K + 1 := by
  let q := Nat.card K
  have hq : 1 < q := Finite.one_lt_card
  let : Fintype K := Fintype.ofFinite K
  let : Fintype L := Fintype.ofFinite L
  have hL : Nat.card L = q ^ 2 := by
    rw [show q = Nat.card K from rfl, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K),
      hKL, ← Nat.card_eq_fintype_card]
  have h := Subgroup.card_ker_mul_card_of_surjective
    (FiniteField.unitsMap_norm_surjective K L)
  rw [Nat.card_units, Nat.card_units, hL] at h
  have hmul : q ^ 2 - 1 = (q + 1) * (q - 1) := by
    have hqq : q ≤ q * q := by simpa using Nat.mul_le_mul_left q hq.le
    rw [add_mul, one_mul, Nat.mul_sub_left_distrib, mul_one, pow_two]
    omega
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq) (h.trans hmul)

/-- A nonzero field norm fiber in a quadratic finite-field extension has
size `q + 1`. The zero fiber is a singleton. -/
theorem card_normFiber (hKL : finrank K L = 2) (a : K) :
    Nat.card {x : L // Algebra.norm K x = a} = if a = 0 then 1 else Nat.card K + 1 := by
  classical
  by_cases ha : a = 0
  · subst a
    let : Unique {x : L // Algebra.norm K x = 0} :=
      ⟨⟨⟨0, Algebra.norm_zero⟩⟩, fun x => Subtype.ext (Algebra.norm_eq_zero_iff.mp x.property)⟩
    simp
  · let f := Units.map (Algebra.norm K (S := L))
    have hne (x : {x : L // Algebra.norm K x = a}) : (x : L) ≠ 0 := by
      intro hx
      apply ha
      rw [← x.property, hx, Algebra.norm_zero]
    let e : {x : L // Algebra.norm K x = a} ≃ {u : Lˣ // f u = Units.mk0 a ha} := {
      toFun := fun x => ⟨Units.mk0 x.val (hne x), Units.ext x.property⟩
      invFun := fun u => ⟨(u.val : L), congrArg Units.val (show f u.val = _ from u.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext (Units.ext rfl) }
    let eK := MonoidHom.fiberEquivKerOfSurjective (FiniteField.unitsMap_norm_surjective K L)
      (Units.mk0 a ha)
    rw [ite_eq_right ha, Nat.card_congr (e.trans eK), card_normKer K L hKL]

omit [Finite K] [Finite L] in
private theorem diagonalNorm_cons {n : ℕ} (y : L) (x : Fin n → L) :
    diagonalNorm K L (Fin.cons y x) = Algebra.norm K y + diagonalNorm K L x := by
  simp [diagonalNorm, Fin.sum_univ_succ]

private def normOneVectorsSuccEquiv (n : ℕ) :
    NormOneVectors K L (n + 1) ≃
      Σ x : Fin n → L, {y : L // Algebra.norm K y = 1 - diagonalNorm K L x} where
  toFun x := ⟨Fin.tail x.val, ⟨x.val 0, by
    have hx := x.property
    change (∑ i, Algebra.norm K (x.val i)) = 1 at hx
    rw [Fin.sum_univ_succ] at hx
    exact eq_sub_of_add_eq hx⟩⟩
  invFun x := ⟨Fin.cons x.2.val x.1, by
    rw [diagonalNorm_cons, x.2.property, sub_add_cancel]⟩
  left_inv x := Subtype.ext (Fin.cons_self_tail x.val)
  right_inv := by
    rintro ⟨x, y⟩
    let z : Fin (n + 1) → L := Fin.cons y.val x
    have htail : Fin.tail z = x := Fin.tail_cons (α := fun _ : Fin (n + 1) => L) y.val x
    refine Sigma.ext ?_ ?_
    · exact htail
    · refine (Subtype.heq_iff_coe_eq (fun w => ?_)).mpr ?_
      · change (Algebra.norm K w = 1 - diagonalNorm K L (Fin.tail z)) ↔
          (Algebra.norm K w = 1 - diagonalNorm K L x)
        rw [htail]
      · change z 0 = y.val
        exact Fin.cons_zero (α := fun _ : Fin (n + 1) => L) y.val x

/-- Appending one coordinate gives one choice over a norm-one tail and
`q + 1` choices over each other tail. -/
theorem card_normOneVectors_succ_add (hKL : finrank K L = 2) (n : ℕ) :
    Nat.card (NormOneVectors K L (n + 1)) + Nat.card K * Nat.card (NormOneVectors K L n) =
      (Nat.card K + 1) * Nat.card K ^ (2 * n) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let : Fintype L := Fintype.ofFinite L
  let q := Nat.card K
  let P (x : Fin n → L) := diagonalNorm K L x = 1
  have hL : Nat.card L = q ^ 2 := by
    rw [show q = Nat.card K from rfl, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K),
      hKL, ← Nat.card_eq_fintype_card]
  have hcard : Fintype.card (Fin n → L) = q ^ (2 * n) := by
    rw [← Nat.card_eq_fintype_card, Nat.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hL, ← pow_mul]
  have hsum : Nat.card (NormOneVectors K L (n + 1)) =
      ∑ x : Fin n → L, if P x then 1 else q + 1 := by
    rw [Nat.card_congr (normOneVectorsSuccEquiv K L n), Nat.card_sigma]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [card_normFiber K L hKL, sub_eq_zero, eq_comm (a := (1 : K))]
  have htail : q * Nat.card (NormOneVectors K L n) =
      ∑ x : Fin n → L, if P x then q else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.card_eq_fintype_card,
      Fintype.card_subtype P]
    exact mul_comm _ _
  change _ + q * Nat.card (NormOneVectors K L n) = (q + 1) * q ^ (2 * n)
  rw [hsum, htail, ← Finset.sum_add_distrib, ← hcard, mul_comm (q + 1), ← Finset.card_univ]
  apply Finset.sum_const_nat
  intro x _
  split <;> simp_all [add_comm]

/-- The norm-one vector count in dimension `n + 1` is
`q ^ n * (q ^ (n + 1) - (-1) ^ (n + 1))`. -/
theorem card_normOneVectors_succ (hKL : finrank K L = 2) (n : ℕ) :
    (Nat.card (NormOneVectors K L (n + 1)) : ℤ) =
      (Nat.card K : ℤ) ^ n * ((Nat.card K : ℤ) ^ (n + 1) - (-1) ^ (n + 1)) := by
  let q : ℤ := Nat.card K
  have hq : q ≠ 0 := by
    dsimp [q]
    exact_mod_cast (Finite.one_lt_card (α := K)).ne_zero
  have h (m : ℕ) : q * (Nat.card (NormOneVectors K L m) : ℤ) =
      q ^ m * (q ^ m - (-1) ^ m) := by
    induction m with
    | zero =>
      have : IsEmpty (NormOneVectors K L 0) := ⟨fun x => by
        have hx := x.property
        rw [diagonalNorm, Fin.sum_univ_zero] at hx
        exact zero_ne_one hx⟩
      simp
    | succ m ih =>
      have hr : (Nat.card (NormOneVectors K L (m + 1)) : ℤ) +
          q * (Nat.card (NormOneVectors K L m) : ℤ) = (q + 1) * q ^ (2 * m) := by
        dsimp [q]
        exact_mod_cast card_normOneVectors_succ_add K L hKL m
      rw [mul_comm 2 m, pow_mul] at hr
      rw [pow_succ q m, pow_succ (-1 : ℤ) m]
      linear_combination q * hr - q * ih
  apply mul_left_cancel₀ hq
  change q * _ = q * (q ^ n * (q ^ (n + 1) - (-1) ^ (n + 1)))
  rw [h (n + 1), pow_succ q n]
  ring

end Langlands.GroupScheme.FiniteHermitian
