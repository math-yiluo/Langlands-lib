import Langlands.Representation.RankinSelberg.CompleteCauchySeries
import Langlands.Representation.RankinSelberg.SymmetricAlternantBridge
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # The Jacobi–Trudi polynomial on matrix entries -/

noncomputable section

namespace Langlands.RealReductive.UnitaryCasimir

open Langlands.GeneralLinear.Spherical

variable {n : ℕ}

private theorem constantCoeff_charpolyRev {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) :
    PowerSeries.constantCoeff (M.charpolyRev : PowerSeries R) = 1 := by
  rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]

private theorem charpolyRev_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    (M.map f).charpolyRev = M.charpolyRev.map f := by
  simp only [Matrix.charpolyRev, ← Polynomial.coe_mapRingHom, RingHom.map_det]
  congr 1
  ext a b
  by_cases hab : a = b <;>
    simp [Matrix.smul_apply, hab, smul_eq_mul, Polynomial.map_C]

/-- The reciprocal characteristic series, defined over any commutative coefficient ring. -/
def matrixCompleteSeries {R : Type*} [CommRing R] (M : Matrix (Fin n) (Fin n) R) :
    PowerSeries R :=
  PowerSeries.invOfUnit (M.charpolyRev : PowerSeries R) 1

@[simp]
theorem matrixCompleteSeries_complex (M : Matrix (Fin n) (Fin n) ℂ) :
    matrixCompleteSeries M = (M.charpoly.reverse : PowerSeries ℂ)⁻¹ := by
  rw [Matrix.reverse_charpoly, matrixCompleteSeries]
  exact PowerSeries.invOfUnit_eq' _ 1 (constantCoeff_charpolyRev M)

theorem matrixCompleteSeries_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (M : Matrix (Fin n) (Fin n) R) :
    matrixCompleteSeries (M.map f) = PowerSeries.map f (matrixCompleteSeries M) := by
  have h (A : Matrix (Fin n) (Fin n) R) :
      matrixCompleteSeries A * (A.charpolyRev : PowerSeries R) = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (constantCoeff_charpolyRev A)
  have he := congrArg (PowerSeries.map f) (h M)
  rw [map_mul, map_one, ← Polynomial.polynomial_map_coe, ← charpolyRev_map] at he
  calc
    matrixCompleteSeries (M.map f) =
        matrixCompleteSeries (M.map f) * (M.map f).charpolyRev *
          PowerSeries.map f (matrixCompleteSeries M) := by
      rw [mul_assoc, mul_comm ((M.map f).charpolyRev : PowerSeries S), he, mul_one]
    _ = _ := by
      unfold matrixCompleteSeries at ⊢
      rw [PowerSeries.invOfUnit_mul _ 1 (constantCoeff_charpolyRev (M.map f)), one_mul]

/-- The Jacobi–Trudi determinant of the complete coefficients of a matrix. -/
def matrixJacobiTrudi {R : Type*} [CommRing R] (α : Fin n → ℤ)
    (M : Matrix (Fin n) (Fin n) R) : R :=
  seriesJacobiTrudi (matrixCompleteSeries M) α

theorem matrixJacobiTrudi_mul_comm {R : Type*} [CommRing R] (α : Fin n → ℤ)
    (A B : Matrix (Fin n) (Fin n) R) :
    matrixJacobiTrudi α (A * B) = matrixJacobiTrudi α (B * A) := by
  simp only [matrixJacobiTrudi, matrixCompleteSeries, ← Matrix.reverse_charpoly,
    Matrix.charpoly_mul_comm A B]

/-- The polynomial obtained by forming the determinant on the matrix of coordinate variables. -/
def jacobiTrudiPolynomial (α : Fin n → ℤ) : MvPolynomial (Fin n × Fin n) ℂ :=
  matrixJacobiTrudi α (Matrix.of fun a b => MvPolynomial.X (a, b))

theorem eval_jacobiTrudiPolynomial (α : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial.eval (fun ab : Fin n × Fin n => M ab.1 ab.2) (jacobiTrudiPolynomial α) =
      matrixJacobiTrudi α M := by
  let f : MvPolynomial (Fin n × Fin n) ℂ →+* ℂ := MvPolynomial.eval fun ab => M ab.1 ab.2
  let N : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) ℂ) :=
    Matrix.of fun a b => MvPolynomial.X (a, b)
  have hN : N.map f = M := by
    ext a b
    simp [N, f]
  change f (seriesJacobiTrudi (matrixCompleteSeries N) α) = _
  rw [← seriesJacobiTrudi_map, ← matrixCompleteSeries_map, hN, matrixJacobiTrudi]

private theorem charpolyRev_diagonal (z : Fin n → ℂ) :
    (Matrix.diagonal z).charpolyRev = ∏ a, (1 - Polynomial.C (z a) * Polynomial.X) := by
  rw [Matrix.charpolyRev, Matrix.diagonal_map Polynomial.C_0, ← Matrix.diagonal_smul]
  change (Matrix.diagonal (fun _ : Fin n => (1 : Polynomial ℂ)) - _).det = _
  rw [Matrix.diagonal_sub, Matrix.det_diagonal]
  apply Finset.prod_congr rfl
  intro a _
  change 1 - Polynomial.X * Polynomial.C (z a) = _
  rw [mul_comm Polynomial.X]

/-- Whenever the reverse characteristic polynomial has the given linear factors, the matrix
Jacobi–Trudi determinant evaluates the symmetric polynomial on those roots. -/
theorem matrixJacobiTrudi_eq_eval (α : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) ℂ)
    (z : Fin n → ℂ) (hz : M.charpolyRev = ∏ a, (1 - Polynomial.C (z a) * Polynomial.X)) :
    matrixJacobiTrudi α M = MvPolynomial.eval z (jacobiTrudi ℂ α) := by
  let f : MvPolynomial (Fin n) ℂ →+* ℂ := MvPolynomial.eval z
  have h := congrArg (PowerSeries.map f) (completeSeries_mul_elementaryProduct (Fin n) ℂ)
  rw [map_mul, map_one] at h
  have hp : PowerSeries.map f
      (∏ a : Fin n, (1 - PowerSeries.C (MvPolynomial.X a) * PowerSeries.X)) =
        (M.charpolyRev : PowerSeries ℂ) := by
    rw [hz, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, map_prod]
    apply Finset.prod_congr rfl
    intro a _
    simp [f, map_sub, Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hp] at h
  have hc : PowerSeries.map f (completeSeries (Fin n) ℂ) = matrixCompleteSeries M := by
    rw [matrixCompleteSeries_complex, Matrix.reverse_charpoly]
    exact (PowerSeries.eq_inv_iff_mul_eq_one (by rw [constantCoeff_charpolyRev]; exact one_ne_zero)).2 h
  rw [matrixJacobiTrudi, ← hc, seriesJacobiTrudi_map, seriesJacobiTrudi_completeSeries]
  rfl

/-- Diagonal restriction of the matrix Jacobi–Trudi determinant. -/
theorem matrixJacobiTrudi_diagonal (α : Fin n → ℤ) (z : Fin n → ℂ) :
    matrixJacobiTrudi α (Matrix.diagonal z) = MvPolynomial.eval z (jacobiTrudi ℂ α) :=
  matrixJacobiTrudi_eq_eval α _ z (charpolyRev_diagonal z)

end Langlands.RealReductive.UnitaryCasimir
