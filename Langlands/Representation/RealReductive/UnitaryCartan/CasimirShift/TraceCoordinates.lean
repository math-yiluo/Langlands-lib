import Langlands.Automorphic.Unramified.MatrixTraceGeneratingSeriesProof
import Langlands.BaseChange.RegularCoefficientSlice
import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift.TracePower

/-! # Characteristic coefficients and power sums -/

noncomputable section

open Finset Matrix Polynomial Langlands.BaseChange Langlands.Automorphic.Unramified
open scoped ContDiff

namespace Langlands.RealReductive.UnitaryCasimir

variable {n : ℕ}

local notation "Mₙ" => Matrix (Fin n) (Fin n) ℂ
local notation "Cₙ" => Fin n → ℂ

private theorem coeff_polynomialOfCoefficients (c : Cₙ) (a : Fin n) :
    (polynomialOfCoefficients c).coeff a = c a := by
  have ha : (a : ℕ) ≠ n := ne_of_lt a.isLt
  simp [polynomialOfCoefficients, coeff_X_pow, ha, finsetSum_coeff, Fin.val_eq_val]

private theorem characteristicPolynomial_eq (M : Mₙ) :
    polynomialOfCoefficients (fun a : Fin n => M.charpoly.coeff a) = M.charpoly := by
  conv_rhs => rw [M.charpoly_monic.as_sum, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  unfold polynomialOfCoefficients
  exact congrArg (X ^ n + ·)
    (Fin.sum_univ_eq_sum_range (fun a : ℕ => C (M.charpoly.coeff a) * X ^ a) n)

private theorem contDiff_companion_entry (a b : Fin n) :
    ContDiff ℝ ∞ fun c : Cₙ => charpolyActionMatrix n (polynomialOfCoefficients c) a b := by
  by_cases hb : (b : ℕ) + 1 = n
  · have he (c : Cₙ) : charpolyActionMatrix n (polynomialOfCoefficients c) a b = -c a := by
      let q := polynomialOfCoefficients c
      let r := ∑ k : Fin n, C (c k) * X ^ (k : ℕ)
      have hq := polynomialOfCoefficients_isMonicOfDegree c
      have hdeg : q.degree = n := (degree_eq_natDegree hq.monic.ne_zero).trans
        (congrArg (fun k : ℕ => (k : WithBot ℕ)) hq.natDegree_eq)
      have hr : r %ₘ q = r := (modByMonic_eq_self_iff hq.monic).mpr
        (hdeg ▸ degree_sum_fin_lt c)
      have heq : (X : ℂ[X]) ^ n = q - r := by simp [q, r, polynomialOfCoefficients]
      change ((X ^ ((b : ℕ) + 1)) %ₘ q).coeff a = -c a
      rw [hb, heq, sub_modByMonic, modByMonic_self hq.monic, hr, zero_sub, coeff_neg]
      simp [r, finsetSum_coeff, Fin.val_eq_val]
    simp only [he]
    exact (contDiff_apply ℝ _ a).neg
  · have he (c : Cₙ) : charpolyActionMatrix n (polynomialOfCoefficients c) a b =
        ((X : ℂ[X]) ^ ((b : ℕ) + 1)).coeff a := by
      let q := polynomialOfCoefficients c
      have hq := polynomialOfCoefficients_isMonicOfDegree c
      have hdeg : q.degree = n := (degree_eq_natDegree hq.monic.ne_zero).trans
        (congrArg (fun k : ℕ => (k : WithBot ℕ)) hq.natDegree_eq)
      change ((X ^ ((b : ℕ) + 1)) %ₘ q).coeff a = _
      rw [(modByMonic_eq_self_iff hq.monic).mpr]
      rw [degree_X_pow, hdeg, Nat.cast_lt]
      have := b.isLt
      omega
    simp only [he]
    exact contDiff_const

/-- The power trace associated to a monic polynomial specified by its lower coefficients. -/
def powerTrace (k : ℕ) (c : Cₙ) : ℂ :=
  Matrix.trace (charpolyActionMatrix n (polynomialOfCoefficients c) ^ k)

theorem contDiff_powerTrace (k : ℕ) : ContDiff ℝ ∞ (powerTrace (n := n) k) := by
  have hs (d : ℕ) (a b : Fin n) : ContDiff ℝ ∞ fun c : Cₙ =>
      (charpolyActionMatrix n (polynomialOfCoefficients c) ^ d) a b := by
    induction d generalizing a b with
    | zero =>
        simp only [pow_zero]
        exact contDiff_const
    | succ d ih =>
        simp only [pow_succ, Matrix.mul_apply]
        exact ContDiff.sum fun j _ => (ih a j).mul (contDiff_companion_entry j b)
  change ContDiff ℝ ∞ fun c : Cₙ =>
    ∑ a, (charpolyActionMatrix n (polynomialOfCoefficients c) ^ k) a a
  exact ContDiff.sum fun a _ => hs k a a

/-- The power trace of a matrix depends only on its characteristic coefficients. -/
theorem powerTrace_charpoly (k : ℕ) (M : Mₙ) :
    powerTrace k (fun a : Fin n => M.charpoly.coeff a) = Matrix.trace (M ^ k) := by
  rw [powerTrace, trace_pow_eq_sum_roots_charpoly_pow, trace_pow_eq_sum_roots_charpoly_pow,
    characteristicPolynomial_eq,
    charpoly_charpolyActionMatrix _ M.charpoly_monic (by simp)]

private theorem charpolyRev_coeff_zero (M : Mₙ) : M.charpolyRev.coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, M.eval_charpolyRev]

private theorem trace_newton (M : Mₙ) (k : ℕ) :
    (↑k + 1 : ℂ) * M.charpolyRev.coeff (k + 1) =
      -∑ b : Fin (k + 1), M.charpolyRev.coeff b * Matrix.trace (M ^ (k - (b : ℕ) + 1)) := by
  let P := M.charpolyRev
  let Q : PowerSeries ℂ := P
  have hQ : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
    rw [show PowerSeries.constantCoeff Q = P.coeff 0 from rfl, charpolyRev_coeff_zero]
    exact one_ne_zero)
  have hs : Q * polynomialTraceSeries P = -(PowerSeries.X * PowerSeries.derivative Q) := by
    unfold polynomialTraceSeries
    change Q * (-PowerSeries.X * PowerSeries.derivative Q * Q⁻¹) = _
    calc
      _ = (Q * Q⁻¹) * -(PowerSeries.X * PowerSeries.derivative Q) := by ring
      _ = _ := by rw [hQ, one_mul]
  have he := congrArg (PowerSeries.coeff (k + 1)) hs
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => PowerSeries.coeff a Q * PowerSeries.coeff b (polynomialTraceSeries P)),
    Finset.sum_range_succ, Nat.sub_self, polynomialTraceSeries_coeff_zero, mul_zero, add_zero,
    map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative] at he
  apply neg_injective
  rw [neg_neg, Fin.sum_univ_eq_sum_range
    (fun b : ℕ => M.charpolyRev.coeff b * Matrix.trace (M ^ (k - b + 1))) (k + 1)]
  calc
    -((↑k + 1 : ℂ) * P.coeff (k + 1)) =
        ∑ b ∈ range (k + 1), PowerSeries.coeff b Q *
          PowerSeries.coeff (k + 1 - b) (polynomialTraceSeries P) := by
      simpa only [Q, Polynomial.coeff_coe, mul_comm (↑k + 1 : ℂ)] using he.symm
    _ = _ := by
      refine Finset.sum_congr rfl fun b hb => ?_
      have hsub : k + 1 - b = k - b + 1 := by
        have := Finset.mem_range.mp hb
        omega
      rw [hsub, matrixTraceGeneratingSeries n M _ (Nat.succ_pos _)]
      simp only [Q, P, Polynomial.coeff_coe, Nat.succ_eq_add_one]

private def powerInput (z : Cₙ) (d : ℕ) : ℂ :=
  if h : d < n then z ⟨d, h⟩ else 0

private theorem contDiff_powerInput (d : ℕ) :
    ContDiff ℝ ∞ fun z : Cₙ => powerInput z d := by
  by_cases h : d < n
  · simpa only [powerInput, dite_eq_left h] using
      (contDiff_apply ℝ (fun _ : Fin n => ℂ) (n := ∞) ⟨d, h⟩)
  · simpa only [powerInput, dite_eq_right h] using
      (contDiff_const : ContDiff ℝ ∞ fun _ : Cₙ => (0 : ℂ))

private def newtonCoefficient (z : Cₙ) (k : ℕ) : ℂ :=
  match k with
  | 0 => 1
  | k + 1 =>
      -(∑ b : Fin (k + 1), newtonCoefficient z b * powerInput z (k - b)) / (↑k + 1)
termination_by k
decreasing_by exact b.isLt

private theorem contDiff_newtonCoefficient (k : ℕ) :
    ContDiff ℝ ∞ fun z : Cₙ => newtonCoefficient z k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
        simp only [newtonCoefficient]
        exact contDiff_const
    | succ k =>
        simp only [newtonCoefficient]
        exact (ContDiff.sum (s := univ) (fun (b : Fin (k + 1)) _ => (ih b b.isLt).mul
          (contDiff_powerInput (k - b)))).neg.div_const _

private theorem newtonCoefficient_trace (M : Mₙ) (k : ℕ) (hk : k ≤ n) :
    newtonCoefficient (fun a : Fin n => Matrix.trace (M ^ ((a : ℕ) + 1))) k =
      M.charpolyRev.coeff k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [newtonCoefficient, charpolyRev_coeff_zero]
    | succ k =>
        rw [newtonCoefficient, div_eq_iff (by exact_mod_cast Nat.succ_ne_zero k)]
        rw [mul_comm, trace_newton]
        congr 1
        refine Finset.sum_congr rfl fun b _ => ?_
        have hb : (b : ℕ) ≤ n := b.isLt.le.trans hk
        have hd : k - (b : ℕ) < n := by omega
        rw [ih b b.isLt hb, powerInput, dite_eq_left hd]

/-- Replace the lower coefficients of each monic polynomial by its first `n` power sums. -/
def powerSumCoordinates {ι : Type*} (c : ι → Cₙ) : ι → Cₙ :=
  fun i a => powerTrace ((a : ℕ) + 1) (c i)

/-- Recover the lower characteristic coefficients by Newton's identities. -/
def coefficientsFromPowerSums {ι : Type*} (z : ι → Cₙ) : ι → Cₙ :=
  fun i a => newtonCoefficient (z i) (n - (a : ℕ))

theorem contDiff_powerSumCoordinates {ι : Type*} [Fintype ι] :
    ContDiff ℝ ∞ (powerSumCoordinates (ι := ι) (n := n)) :=
  contDiff_pi.2 fun i => contDiff_pi.2 fun a =>
    (contDiff_powerTrace ((a : ℕ) + 1)).comp (contDiff_apply ℝ _ i)

theorem contDiff_coefficientsFromPowerSums {ι : Type*} [Fintype ι] :
    ContDiff ℝ ∞ (coefficientsFromPowerSums (ι := ι) (n := n)) :=
  contDiff_pi.2 fun i => contDiff_pi.2 fun a =>
    (contDiff_newtonCoefficient (n - (a : ℕ))).comp (contDiff_apply ℝ _ i)

/-- The characteristic coefficients of all ambient matrix factors. -/
def characteristicCoordinates {ι : Type*} (M : ProductMatrices ι n) : ι → Cₙ :=
  fun i a => (M i).charpoly.coeff a

/-- The first `n` power traces of all ambient matrix factors. -/
def matrixPowerCoordinates {ι : Type*} (M : ProductMatrices ι n) : ι → Cₙ :=
  fun i a => tracePower i ((a : ℕ) + 1) M

theorem powerSumCoordinates_characteristicCoordinates {ι : Type*} (M : ProductMatrices ι n) :
    powerSumCoordinates (characteristicCoordinates M) = matrixPowerCoordinates M := by
  funext i a
  exact powerTrace_charpoly ((a : ℕ) + 1) (M i)

theorem coefficientsFromPowerSums_matrixPowerCoordinates {ι : Type*}
    (M : ProductMatrices ι n) :
    coefficientsFromPowerSums (matrixPowerCoordinates M) = characteristicCoordinates M := by
  funext i a
  change newtonCoefficient (fun b : Fin n => Matrix.trace (M i ^ ((b : ℕ) + 1)))
    (n - (a : ℕ)) = (M i).charpoly.coeff a
  rw [newtonCoefficient_trace _ _ (Nat.sub_le ..), ← (M i).reverse_charpoly, coeff_reverse,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Polynomial.revAt_le (Nat.sub_le ..),
    Nat.sub_sub_self a.isLt.le]

theorem coefficientsFromPowerSums_powerSumCoordinates {ι : Type*} (c : ι → Cₙ) :
    coefficientsFromPowerSums (powerSumCoordinates c) = c := by
  let M : ProductMatrices ι n := fun i =>
    charpolyActionMatrix n (polynomialOfCoefficients (c i))
  have hc : characteristicCoordinates M = c := by
    funext i a
    have h := polynomialOfCoefficients_isMonicOfDegree (c i)
    change (charpolyActionMatrix n (polynomialOfCoefficients (c i))).charpoly.coeff a = _
    rw [charpoly_charpolyActionMatrix _ h.monic h.natDegree_eq,
      coeff_polynomialOfCoefficients]
  rw [← hc, powerSumCoordinates_characteristicCoordinates,
    coefficientsFromPowerSums_matrixPowerCoordinates]

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra

theorem contDiff_matrixPowerCoordinates {ι : Type*} [Fintype ι] :
    ContDiff ℝ ∞ (matrixPowerCoordinates (ι := ι) (n := n)) :=
  contDiff_pi.2 fun i => contDiff_pi.2 fun a => contDiff_tracePower i ((a : ℕ) + 1)

theorem contDiff_characteristicCoordinates {ι : Type*} [Fintype ι] :
    ContDiff ℝ ∞ (characteristicCoordinates (ι := ι) (n := n)) := by
  have he : characteristicCoordinates (ι := ι) (n := n) =
      coefficientsFromPowerSums ∘ matrixPowerCoordinates :=
    funext fun M => (coefficientsFromPowerSums_matrixPowerCoordinates M).symm
  rw [he]
  exact contDiff_coefficientsFromPowerSums.comp contDiff_matrixPowerCoordinates

end Langlands.RealReductive.UnitaryCasimir
