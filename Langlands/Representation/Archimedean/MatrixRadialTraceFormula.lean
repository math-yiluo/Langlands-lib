import Langlands.Representation.Archimedean.MatrixRadialTraceRecursion
import Langlands.Representation.Archimedean.MatrixRadialVandermonde
import Langlands.Representation.Archimedean.MatrixRadialSymbolSpecialization

/-! # The matrix radial trace formula -/

noncomputable section

open Finset

namespace Langlands.Archimedean

variable {R : Type*} [CommRing R] [Algebra ℂ R] {n : ℕ}
variable (a : Fin n → R) (D : Fin n → Derivation ℂ R R)
variable (hc : ∀ i j, Commute (D i).toLinearMap (D j).toLinearMap)

local notation "U" => VermaGL.glU n
local notation "e" => VermaGL.unitU n
local notation "G" => VermaCentral.Gm n
local notation "δ" => Matrix.det (Matrix.vandermonde a)
local notation "b" => matrixRadialRootRatio a
local notation "P" => (fun i => Derivation.toLinearMap (D i))

omit [Algebra ℂ R] in
private theorem rootRatio_diag (i : Fin n) : b i i = 0 := by
  simp [matrixRadialRootRatio, Ring.inverse_zero]

private theorem vandermonde_mul_traceStep
    (ha : ∀ i j, i ≠ j → IsUnit (a i - a j))
    (hD : ∀ i j, D i (a j) = if j = i then a j else 0)
    (F : Fin n → R) (i : Fin n) :
    δ * matrixRadialTraceStep b (fun j => D j) F i =
      D i (δ * F i) - ∑ j, b i j * (δ * F j) := by
  have hsum : ∑ j, b i j * (δ * F j) = ∑ j ∈ univ.erase i, b i j * (δ * F j) := by
    rw [← sum_erase_add univ _ (mem_univ i), rootRatio_diag, zero_mul, add_zero]
  have hcomm : δ * (∑ j ∈ univ.erase i, b i j * F j) =
      ∑ j ∈ univ.erase i, b i j * (δ * F j) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm δ (b i j) (F j)
  rw [matrixRadialTraceStep, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    hsum, matrixVandermonde_logDerivative a D ha hD]
  simp_rw [mul_sub]
  rw [sum_sub_distrib, ← sum_mul, mul_add, mul_sub, hcomm]
  ring

/-- After multiplication by the Vandermonde, the twisted trace of a Gelfand
element times `z` acts by the corresponding constant-coefficient symbol. -/
def MatrixRadialTraceFormulaStatement : Prop :=
  (∀ i j, i ≠ j → IsUnit (a i - a j)) →
    (∀ i j, D i (a j) = if j = i then a j else 0) →
    ∀ T : U →ₗ[ℂ] R,
      (∀ i j v, a j * T (e i j * v) = a i * T (v * e i j)) →
      (∀ i v, T (e i i * v) = D i (T v)) →
      ∀ (z : U), (∀ i j, Commute z (e i j)) →
        ∀ r : ℕ, δ * T (VermaCentral.gel n r * z) =
          matrixRadialSpectralEvaluation P hc (matrixRadialPolynomialSymbol (n := n) ℂ r)
            (δ * T z)

theorem matrixRadialTraceFormula : MatrixRadialTraceFormulaStatement a D hc := by
  intro ha hD T hT hdiag z hz r
  have hb (i j : Fin n) (hij : i ≠ j) : b i j * (a i - a j) = a i :=
    matrixRadialRootRatio_mul a ha hij
  have hrec (s : ℕ) (i : Fin n) :
      δ * T ((G ^ s) i i * z) =
        matrixRadialDifferentialSequence P b (δ * T z) s i := by
    induction s generalizing i with
    | zero => simp [matrixRadialDifferentialSequence]
    | succ s ih =>
      rw [congrFun (matrixRadialTraceRecursion a b ha hb T (fun j => D j) hT hdiag z hz s) i,
        vandermonde_mul_traceStep a D ha hD]
      simp only [ih, matrixRadialDifferentialSequence, smul_eq_mul]
      rfl
  have hunit (i j : Fin n) : IsUnit (a i - a j) ∨ i = j := by
    by_cases h : i = j
    · exact Or.inr h
    · exact Or.inl (ha i j h)
  have hroot (i j : Fin n) : b i j * (a i - a j) = if i = j then 0 else a i := by
    by_cases h : i = j
    · subst j
      simp
    · rw [ite_eq_right h, hb i j h]
  have hP (i : Fin n) (x v : R) : P i (x • v) = D i x • v + x • P i v := by
    change D i (x * v) = D i x * v + x * D i v
    simpa only [smul_eq_mul, mul_comm v (D i x), add_comm] using (D i).leibniz x v
  rw [VermaCentral.gel, sum_mul, map_sum, mul_sum]
  simp only [hrec]
  exact matrixRadialSymbolSpecialization a D P b hc hunit hroot (rootRatio_diag a) hD hP r _

end Langlands.Archimedean
