import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination

/-! # Vandermonde conjugation of the quadratic matrix radial operator -/

noncomputable section

set_option autoImplicit false

open Finset

namespace Langlands.Archimedean

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
variable {n : ℕ} (a : Fin n → R) (D : Fin n → Derivation k R R)

private theorem derivation_prod_of_eq_mul {ι : Type*} (d : Derivation k R R)
    (s : Finset ι) (f b : ι → R) (h : ∀ i ∈ s, d (f i) = b i * f i) :
    d (∏ i ∈ s, f i) = (∑ i ∈ s, b i) * (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi, d.leibniz, smul_eq_mul, smul_eq_mul,
      h i (mem_insert_self i s), ih (fun j hj => h j (mem_insert_of_mem hj))]
    ring

/-- The first-order coefficient of an ordered pair of distinct eigenvalues. -/
def matrixRadialRootRatio (i j : Fin n) : R := a i * Ring.inverse (a i - a j)

theorem matrixRadialRootRatio_mul
    (ha : ∀ i j, i ≠ j → IsUnit (a i - a j)) {i j : Fin n} (hij : i ≠ j) :
    matrixRadialRootRatio a i j * (a i - a j) = a i := by
  rw [matrixRadialRootRatio, mul_assoc, Ring.inverse_mul_cancel _ (ha i j hij), mul_one]

private theorem matrixRadialRootRatio_mul_swap
    (ha : ∀ i j, i ≠ j → IsUnit (a i - a j)) {i j : Fin n} (hij : i ≠ j) :
    matrixRadialRootRatio a i j * (a j - a i) = -a i := by
  linear_combination -(matrixRadialRootRatio_mul a ha hij)

theorem matrixRadialRootRatio_add_swap
    (ha : ∀ i j, i ≠ j → IsUnit (a i - a j)) {i j : Fin n} (hij : i ≠ j) :
    matrixRadialRootRatio a i j + matrixRadialRootRatio a j i = 1 := by
  apply (ha i j hij).mul_left_inj.mp
  rw [one_mul, add_mul, matrixRadialRootRatio_mul a ha hij,
    matrixRadialRootRatio_mul_swap a ha hij.symm, sub_eq_add_neg]

/-- The derivative of the Vandermonde is its product with the sum of the
root ratios involving the differentiated entry. -/
theorem matrixVandermonde_logDerivative
    (ha : ∀ i j, i ≠ j → IsUnit (a i - a j))
    (hD : ∀ i j, D i (a j) = if j = i then a j else 0) (i : Fin n) :
    D i (Matrix.vandermonde a).det =
      (∑ j ∈ univ.erase i, matrixRadialRootRatio a i j) * (Matrix.vandermonde a).det := by
  let b := matrixRadialRootRatio a
  let c (p q : Fin n) := (if q = i then b i p else 0) + (if p = i then b i q else 0)
  have hroot (p q : Fin n) (hpq : p < q) :
      D i (a q - a p) = c p q * (a q - a p) := by
    by_cases hq : q = i
    · subst q
      simp [c, b, map_sub, hD, ne_of_lt hpq, matrixRadialRootRatio_mul a ha
        (ne_of_lt hpq).symm]
    by_cases hp : p = i
    · subst p
      simp [c, b, map_sub, hD, hq, matrixRadialRootRatio_mul_swap a ha (Ne.symm hq)]
    simp [c, map_sub, hD, hp, hq]
  have hordered :
      (∑ p : Fin n, ∑ q ∈ Ioi p, if q = i then b i p else 0) = ∑ p ∈ Iio i, b i p := by
    rw [Finset.sum_comm' (s' := Iio) (t' := univ) (by simp)]
    rw [Finset.sum_congr rfl (g := fun q =>
      if q = i then ∑ p ∈ Iio q, b i p else 0) (fun q _ => by split_ifs <;> simp)]
    simp
  have hreverse :
      (∑ p : Fin n, ∑ q ∈ Ioi p, if p = i then b i q else 0) = ∑ q ∈ Ioi i, b i q := by
    rw [Finset.sum_congr rfl (g := fun p =>
      if p = i then ∑ q ∈ Ioi p, b i q else 0) (fun p _ => by split_ifs <;> simp)]
    simp
  have hsplit : Iio i ∪ Ioi i = univ.erase i := by
    ext j
    simpa only [mem_union, mem_Ioi, mem_Iio, mem_erase, mem_univ, and_true] using
      (lt_or_lt_iff_ne (a := j) (b := i))
  rw [Matrix.det_vandermonde,
    derivation_prod_of_eq_mul (D i) univ _ (fun p => ∑ q ∈ Ioi p, c p q)
      (fun p _ => derivation_prod_of_eq_mul (D i) _ _ _ (fun q hq => hroot p q (mem_Ioi.mp hq)))]
  congr 1
  simp only [c, sum_add_distrib, hordered, hreverse]
  rw [← sum_union (disjoint_Ioi_Iio i).symm, hsplit]

/-- The constant-coefficient quadratic operator for the unshifted Vandermonde. -/
def matrixCartanQuadratic (f : R) : R :=
  ∑ i, (D i (D i f) - ((n : R) - 1) * D i f)

variable (R n) in
/-- The eigenvalue of `matrixCartanQuadratic` on the Vandermonde. -/
def matrixVandermondeEigenvalue : R :=
  ∑ j : Fin n, ((j.val : R) ^ 2 - ((n : R) - 1) * (j.val : R))

theorem matrixCartanQuadratic_vandermonde
    (hD : ∀ i j, D i (a j) = if j = i then a j else 0) :
    matrixCartanQuadratic D (Matrix.vandermonde a).det =
      matrixVandermondeEigenvalue R n * (Matrix.vandermonde a).det := by
  let monomial (σ : Equiv.Perm (Fin n)) := ∏ j : Fin n, a (σ j) ^ j.val
  have hmonomial (i : Fin n) (σ : Equiv.Perm (Fin n)) :
      D i (monomial σ) = ((σ.symm i).val : R) * monomial σ := by
    have hpow (j : Fin n) :
        D i (a (σ j) ^ j.val) =
          (if j = σ.symm i then (j.val : R) else 0) * (a (σ j) ^ j.val) := by
      by_cases hj : j = σ.symm i
      · have hj' : σ j = i := by rw [hj, Equiv.apply_symm_apply]
        simp only [(D i).leibniz_pow, hD, ite_eq_left hj', ite_eq_left hj, smul_eq_mul, nsmul_eq_mul]
        cases j.val with
        | zero => simp
        | succ m => rw [Nat.succ_sub_one, pow_succ]
      · have hj' : σ j ≠ i := fun h => hj (σ.eq_symm_apply.mpr h)
        simp [hj, hj', (D i).leibniz_pow, hD]
    calc
      _ = (∑ j : Fin n, if j = σ.symm i then (j.val : R) else 0) * monomial σ :=
        derivation_prod_of_eq_mul (D i) univ _ _ (fun j _ => hpow j)
      _ = _ := by simp
  have hsecond (i : Fin n) (σ : Equiv.Perm (Fin n)) :
      D i (D i (monomial σ)) = ((σ.symm i).val : R) ^ 2 * monomial σ := by
    rw [hmonomial, (D i).leibniz, (D i).map_natCast, smul_eq_mul, smul_zero, add_zero,
      hmonomial, pow_two, mul_assoc]
  have hdet : (Matrix.vandermonde a).det =
      ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • monomial σ := by
    simp only [Matrix.det_apply, Matrix.vandermonde_apply, monomial]
  simp only [hdet, matrixCartanQuadratic, map_sum, Derivation.map_smul_of_tower,
    mul_sum, mul_smul_comm,
    ← smul_sub, ← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [← smul_sum]
  simp only [hsecond]
  simp only [hmonomial, ← mul_assoc, ← sub_mul]
  rw [← sum_mul, matrixVandermondeEigenvalue,
    Equiv.sum_comp σ.symm (fun j => (j.val : R) ^ 2 - ((n : R) - 1) * (j.val : R))]

/-- The quadratic operator on the unnormalized restriction to diagonal points. -/
def matrixRadialQuadratic (f : R) : R :=
  ∑ i, (D i (D i f) +
    ∑ j ∈ univ.erase i, matrixRadialRootRatio a i j * (D i f - D j f))

private theorem matrixRadialQuadratic_eq
    (ha : ∀ i j, i ≠ j → IsUnit (a i - a j)) (f : R) :
    matrixRadialQuadratic a D f =
      ∑ i, (D i (D i f) +
        (2 * (∑ j ∈ univ.erase i, matrixRadialRootRatio a i j) - ((n : R) - 1)) * D i f) := by
  let b := matrixRadialRootRatio a
  have hswap :
      (∑ i : Fin n, ∑ j ∈ univ.erase i, b i j * D j f) =
        ∑ i : Fin n, ∑ j ∈ univ.erase i, b j i * D i f := by
    apply Finset.sum_comm'
    intro i j
    simp [ne_comm]
  have hsum (i : Fin n) :
      (∑ j ∈ univ.erase i, b i j) - (∑ j ∈ univ.erase i, b j i) =
        2 * (∑ j ∈ univ.erase i, b i j) - ((n : R) - 1) := by
    have hcount : (∑ _j ∈ univ.erase i, (1 : R)) = (n : R) - 1 := by
      have h := Finset.sum_erase_add univ (fun _ : Fin n => (1 : R)) (mem_univ i)
      simpa only [← eq_sub_iff_add_eq, sum_const, nsmul_eq_mul, mul_one, card_univ,
        Fintype.card_fin] using h
    have hadd : (∑ j ∈ univ.erase i, b i j) + (∑ j ∈ univ.erase i, b j i) = (n : R) - 1 := by
      rw [← sum_add_distrib, ← hcount]
      exact sum_congr rfl (fun j hj => matrixRadialRootRatio_add_swap a ha (mem_erase.mp hj).1.symm)
    linear_combination -hadd
  simp only [matrixRadialQuadratic, ← show b = matrixRadialRootRatio a from rfl, mul_sub,
    sum_add_distrib, sum_sub_distrib, hswap]
  rw [← sum_sub_distrib]
  congr 1
  exact sum_congr rfl fun i _ => by rw [← sum_mul, ← sum_mul, ← sub_mul, hsum]

/-- Conjugation by the Vandermonde removes the variable coefficients of the
quadratic matrix radial operator. -/
def MatrixRadialVandermondeStatement : Prop :=
  (∀ i j, i ≠ j → IsUnit (a i - a j)) →
    (∀ i j, D i (a j) = if j = i then a j else 0) →
    ∀ f : R, matrixCartanQuadratic D ((Matrix.vandermonde a).det * f) =
      (Matrix.vandermonde a).det *
        (matrixRadialQuadratic a D f + matrixVandermondeEigenvalue R n * f)

theorem matrixRadialVandermonde : MatrixRadialVandermondeStatement a D := by
  intro ha hD f
  let δ := (Matrix.vandermonde a).det
  let c := (n : R) - 1
  have hleib (i : Fin n) :
      D i (D i (δ * f)) - c * D i (δ * f) =
        (D i (D i δ) - c * D i δ) * f +
          δ * (D i (D i f) +
            (2 * (∑ j ∈ univ.erase i, matrixRadialRootRatio a i j) - c) * D i f) := by
    calc
      _ = (D i (D i δ) - c * D i δ) * f +
          δ * (D i (D i f) - c * D i f) + 2 * D i δ * D i f := by
        simp only [Derivation.leibniz, map_add, smul_eq_mul]
        ring
      _ = _ := by
        rw [show D i δ = _ from matrixVandermonde_logDerivative a D ha hD i]
        ring
  simp only [matrixCartanQuadratic, ← show δ = (Matrix.vandermonde a).det from rfl,
    ← show c = (n : R) - 1 from rfl, hleib, sum_add_distrib]
  rw [← sum_mul, ← mul_sum]
  change matrixCartanQuadratic D δ * f + δ * _ = _
  rw [matrixCartanQuadratic_vandermonde a D hD, matrixRadialQuadratic_eq a D ha]
  ring

end Langlands.Archimedean
