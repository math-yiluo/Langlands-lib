import Langlands.Algebra.HahnSeriesCalculus
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Basic.Complex.Basic

/-!
# Cartan word polynomials for a product of geometric series

Use two variables for each geometric factor, one for its argument and one for
its sum. Differentiating a factor replaces its sum by the argument times the
square of the sum, with the corresponding weight as coefficient.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Langlands.Algebra

open MvPolynomial
open HahnSeries

noncomputable section

variable {I J : Type*}

/-- The weighted derivative of the argument and sum variables of a geometric series. -/
def geometricWordDerivation (c : I → ℂ) :
    Derivation ℂ (MvPolynomial (I ⊕ I) ℂ) (MvPolynomial (I ⊕ I) ℂ) :=
  MvPolynomial.mkDerivation ℂ (Sum.elim (fun i => c i • X (Sum.inl i))
    (fun i => c i • (X (Sum.inl i) * X (Sum.inr i) ^ 2)))

variable [Fintype I]

/-- The polynomial obtained by applying the letter operators `ν j + D (c j)`
to the product of the geometric sum variables, in word order. -/
def geometricWord (ν : J → ℂ) (c : J → I → ℂ) : List J → MvPolynomial (I ⊕ I) ℂ
  | [] => ∏ i : I, X (Sum.inr i)
  | j :: w => ν j • geometricWord ν c w + geometricWordDerivation (c j) (geometricWord ν c w)

omit [Fintype I] in
/-- The chain rule for a polynomial in the argument and sum variables. -/
theorem aeval_geometricWordDerivation {A : Type*} [CommRing A] [Algebra ℂ A]
    (q s : I → A) (D : Derivation ℂ A A) (c : I → ℂ)
    (hq : ∀ i, D (q i) = c i • q i) (hs : ∀ i, D (s i) = c i • (q i * s i ^ 2))
    (p : MvPolynomial (I ⊕ I) ℂ) :
    aeval (Sum.elim q s) (geometricWordDerivation c p) = D (aeval (Sum.elim q s) p) := by
  have hX (i : I ⊕ I) : aeval (Sum.elim q s) (geometricWordDerivation c (X i)) =
      D (aeval (Sum.elim q s) (X i : MvPolynomial (I ⊕ I) ℂ)) := by
    rcases i with i | i
    · simpa [geometricWordDerivation] using (hq i).symm
    · simpa [geometricWordDerivation] using (hs i).symm
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show (C a : MvPolynomial (I ⊕ I) ℂ) = algebraMap ℂ _ a by rfl]
    simp
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | mul_X p i hp =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hp, hX]

private theorem orderTop_pos_single {A : Type*} [CommSemiring A] {d : ℝ} (hd : 0 < d) (a : A) :
    0 < (HahnSeries.single d a).orderTop :=
  (show (0 : WithTop ℝ) < (d : WithTop ℝ) by exact_mod_cast hd).trans_le orderTop_single_le

private theorem derivative_geometricSum {A : Type*} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) {q s : A} (h : (1 - q) * s = 1) {c : ℂ}
    (hq : D q = c • q) : D s = c • (q * s ^ 2) := by
  have hd := congrArg D h
  rw [D.leibniz, D.map_one_eq_zero, map_sub, D.map_one_eq_zero, zero_sub, smul_eq_mul,
    smul_eq_mul, mul_neg, add_eq_zero_iff_eq_neg, neg_neg, hq] at hd
  calc
    D s = s * ((1 - q) * D s) := by rw [← mul_assoc, mul_comm s, h, one_mul]
    _ = c • (q * s ^ 2) := by rw [hd, mul_smul_comm, mul_smul_comm]; congr 1; ring

private def hahnVariable (d : I → ℝ) (i : I) : HahnSeries ℝ (MvPolynomial I ℂ) :=
  HahnSeries.single (d i) (X i)

private def weightedDerivation (c : I → ℂ) :
    Derivation ℂ (MvPolynomial I ℂ) (MvPolynomial I ℂ) :=
  MvPolynomial.mkDerivation ℂ (fun i => c i • X i)

omit [Fintype I] in
private theorem weightedDerivation_X_pow (c : I → ℂ) (i : I) (n : ℕ) :
    weightedDerivation c (X i ^ n) = ((n : ℂ) * c i) • X i ^ n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Derivation.leibniz_pow, Nat.add_sub_cancel, show weightedDerivation c (X i) =
      c i • X i by simp [weightedDerivation], smul_eq_mul, mul_smul_comm, ← pow_succ,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

omit [Fintype I] in
private theorem weightedDerivation_prod (c : I → ℂ) (e : I → ℕ) (t : Finset I) :
    weightedDerivation c (∏ i ∈ t, X i ^ e i) =
      (∑ i ∈ t, (e i : ℂ) * c i) • (∏ i ∈ t, X i ^ e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Derivation.leibniz,
      weightedDerivation_X_pow, ih, smul_eq_mul, smul_eq_mul, mul_smul_comm,
      mul_smul_comm, mul_comm (∏ x ∈ t, X x ^ e x), ← add_smul, add_comm]

omit [Fintype I] in
private theorem prod_hahnVariable_pow (d : I → ℝ) (e : I → ℕ) (t : Finset I) :
    (∏ i ∈ t, hahnVariable d i ^ e i) =
      HahnSeries.single (∑ i ∈ t, (e i : ℝ) * d i) (∏ i ∈ t, X i ^ e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, ih, hahnVariable,
      HahnSeries.single_pow, HahnSeries.single_mul_single, nsmul_eq_mul]

private theorem coeff_aeval_geometricWord_polynomial
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (ν : J → ℂ) (c : J → I → ℂ)
    (w : List J) (r : ℝ) (t : Finset (I → ℕ))
    (ht : ∀ e, e ∈ t ↔ (∑ i, (e i : ℝ) * d i) = r) :
    (aeval (Sum.elim (hahnVariable d)
      (fun i => (SummableFamily.powers (hahnVariable d i)).hsum)) (geometricWord ν c w)).coeff r =
      ∑ e ∈ t, (w.map (fun j => ν j + ∑ i, (e i : ℂ) * c j i)).prod •
        (∏ i, X i ^ e i) := by
  classical
  let q := hahnVariable d
  let s (i : I) := (SummableFamily.powers (q i)).hsum
  have hpos (i : I) : 0 < (q i).orderTop := orderTop_pos_single (hd i) (X i)
  have hD (j : J) (p : MvPolynomial (I ⊕ I) ℂ) :
      aeval (Sum.elim q s) (geometricWordDerivation (c j) p) =
        hahnCoeffDerivation (weightedDerivation (c j)) (aeval (Sum.elim q s) p) := by
    have hq (i : I) : hahnCoeffDerivation (weightedDerivation (c j)) (q i) = c j i • q i := by
      rw [show q i = HahnSeries.single (d i) (X i) from rfl, hahnCoeffDerivation_single]
      ext g
      by_cases hg : g = d i <;> simp [weightedDerivation, hg]
    exact aeval_geometricWordDerivation q s _ (c j) hq
      (fun i => derivative_geometricSum _ (SummableFamily.one_sub_self_mul_hsum_powers (hpos i))
        (hq i)) p
  change (aeval (Sum.elim q s) (geometricWord ν c w)).coeff r = _
  induction w with
  | nil =>
    let F := hahnProductFamily (fun i => SummableFamily.powers (q i))
    have hterm (e : I → ℕ) :
        F e = HahnSeries.single (∑ i, (e i : ℝ) * d i) (∏ i, X i ^ e i) := by
      rw [show F e = _ from hahnProductFamily_apply _ _, ← prod_hahnVariable_pow]
      exact Finset.prod_congr rfl fun i _ =>
        SummableFamily.powers_of_orderTop_pos (hpos i) (e i)
    have hsupport : {e | (F e).coeff r ≠ 0} ⊆ (↑t : Set (I → ℕ)) := by
      intro e he
      apply (ht e).2
      by_contra hn
      apply he
      rw [hterm, HahnSeries.coeff_single_of_ne (Ne.symm hn)]
    simp only [geometricWord, map_prod, aeval_X, Sum.elim_inr, List.map_nil, List.prod_nil, one_smul]
    rw [show (∏ i, s i) = F.hsum from (hahnProductFamily_hsum _).symm,
      SummableFamily.coeff_hsum_eq_sum_of_subset hsupport]
    exact Finset.sum_congr rfl fun e he => by
      rw [hterm, (ht e).1 he, HahnSeries.coeff_single_same]
  | cons j w ih =>
    simp only [geometricWord, map_add, map_smul, hD, HahnSeries.coeff_add, HahnSeries.coeff_smul,
      hahnCoeffDerivation_coeff, ih]
    rw [← Derivation.coeFn_coe, map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Derivation.coeFn_coe, Derivation.map_smul, weightedDerivation_prod, smul_smul,
      ← add_smul, List.map_cons, List.prod_cons]
    congr 1
    ring

omit [Fintype I] in
private theorem hahnCoeffAlgHom_hsum_powers_single {A B : Type*}
    [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]
    (f : A →ₐ[ℂ] B) {d : ℝ} (hd : 0 < d) (a : A) :
    hahnCoeffAlgHom f (SummableFamily.powers (HahnSeries.single d a)).hsum =
      (SummableFamily.powers (HahnSeries.single d (f a))).hsum := by
  have h := congrArg (hahnCoeffAlgHom f)
    (SummableFamily.one_sub_self_mul_hsum_powers (orderTop_pos_single hd a))
  simp only [map_mul, map_one, map_sub, hahnCoeffAlgHom_single] at h
  exact left_inv_eq_right_inv ((mul_comm _ _).trans h)
    (SummableFamily.one_sub_self_mul_hsum_powers (orderTop_pos_single hd (f a)))

/-- Evaluate a Cartan word on a product of positive-degree Hahn geometric factors.
The coefficient at a given degree is a sum over the exponent tuples of that degree. -/
theorem coeff_aeval_hahnGeometricWord
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (a : I → ℂ) (ν : J → ℂ) (c : J → I → ℂ)
    (w : List J) (r : ℝ) (t : Finset (I → ℕ))
    (ht : ∀ e, e ∈ t ↔ (∑ i, (e i : ℝ) * d i) = r) :
    (aeval (Sum.elim (fun i => HahnSeries.single (d i) (a i))
      (fun i => (SummableFamily.powers (HahnSeries.single (d i) (a i))).hsum))
      (geometricWord ν c w)).coeff r =
      ∑ e ∈ t, (w.map (fun j => ν j + ∑ i, (e i : ℂ) * c j i)).prod *
        (∏ i, a i ^ e i) := by
  let f : MvPolynomial I ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval a
  let q := hahnVariable d
  let s (i : I) := (SummableFamily.powers (q i)).hsum
  have heval :
      (fun i => hahnCoeffAlgHom f (Sum.elim q s i)) =
        Sum.elim (fun i => HahnSeries.single (d i) (a i))
          (fun i => (SummableFamily.powers (HahnSeries.single (d i) (a i))).hsum) := by
    funext i
    rcases i with i | i
    · simp [f, q, hahnVariable]
    · simp [f, q, s, hahnVariable, hahnCoeffAlgHom_hsum_powers_single, hd i]
  rw [← heval, ← MvPolynomial.comp_aeval_apply (Sum.elim q s),
    hahnCoeffAlgHom_coeff, coeff_aeval_geometricWord_polynomial d hd ν c w r t ht]
  simp [f, smul_eq_mul]

end

end Langlands.Algebra
