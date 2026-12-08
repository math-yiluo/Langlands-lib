import Langlands.Representation.Archimedean.ComplexGenericLargeReduction
import Langlands.Representation.Archimedean.LowerVermaCentral
import Langlands.Representation.Whittaker.Iwasawa

/-! # The trace Casimir under diagonal twisted evaluation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

local notation "U" => VermaGL.glU n
local notation "e" => VermaGL.unitU n

/-- A diagonal matrix acts on the matrix-unit basis by ratios of its entries. -/
theorem diagonalUnits_conjLieB_stdBasis (a : Fin n → ℂˣ) (i j : Fin n) :
    ComplexGenericLarge.conjLieB (Iwasawa.diagonalUnits a)
      (Matrix.stdBasis ℂ (Fin n) (Fin n) (i, j)) =
    ((a i : ℂ) / (a j : ℂ)) • Matrix.stdBasis ℂ (Fin n) (Fin n) (i, j) := by
  rw [Matrix.stdBasis_eq_single, ComplexGenericLarge.conjLieB_apply, ← map_inv,
    Iwasawa.diagonalUnits_val, Iwasawa.diagonalUnits_val]
  ext s t
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply]
  by_cases hs : i = s <;> by_cases ht : j = t <;>
    simp [hs, ht, div_eq_mul_inv]

theorem diagonalRatio_eq_one_iff {a : Fin n → ℂˣ}
    (ha : Function.Injective (fun i => (a i : ℂ))) (i j : Fin n) :
    (a i : ℂ) / (a j : ℂ) = 1 ↔ i = j := by
  rw [div_eq_iff (Units.ne_zero (a j)), one_mul]
  exact ⟨fun h => ha h, fun h => congrArg (fun p => (a p : ℂ)) h⟩

private theorem twistedTrace_unitU_mul_transpose (a : Fin n → ℂˣ)
    (ha : Function.Injective (fun i => (a i : ℂ))) (T : U →ₗ[ℂ] ℂ)
    (hT : ∀ i j (v : U), T (e i j * v) = ((a i : ℂ) / (a j : ℂ)) • T (v * e i j))
    (z : U) (hz : ∀ i j, Commute z (e i j)) {i j : Fin n} (hij : i ≠ j) :
    T ((e i j * e j i) * z) =
      ((a i : ℂ) / ((a i : ℂ) - (a j : ℂ))) * T ((e i i - e j j) * z) := by
  have hratio : T ((e i j * e j i) * z) =
      ((a i : ℂ) / (a j : ℂ)) * T ((e j i * e i j) * z) := by
    simpa only [mul_assoc, (hz i j).eq, smul_eq_mul] using hT i j (e j i * z)
  have hscaled : T ((e i j * e j i) * z) * (a j : ℂ) =
      (a i : ℂ) * T ((e j i * e i j) * z) := by
    rw [hratio]
    field_simp [Units.ne_zero (a j)]
  have hdiff : T ((e i j * e j i) * z) - T ((e j i * e i j) * z) =
      T ((e i i - e j j) * z) := by
    rw [← map_sub, ← sub_mul, VermaCentral.unitU_comm, ite_eq_left rfl, ite_eq_left rfl]
  rw [div_mul_eq_mul_div, eq_div_iff (sub_ne_zero.mpr (ha.ne hij))]
  linear_combination (a i : ℂ) * hdiff - hscaled

variable (n) in
/-- Twisted evaluation of the trace Casimir, possibly followed by a central
factor, uses only diagonal derivatives and first-order root corrections. -/
def MatrixRadialCasimirStatement : Prop :=
  ∀ (a : Fin n → ℂˣ), Function.Injective (fun i => (a i : ℂ)) →
    ∀ (T : U →ₗ[ℂ] ℂ),
    (∀ i j (v : U), T (e i j * v) = ((a i : ℂ) / (a j : ℂ)) • T (v * e i j)) →
    ∀ z : U, (∀ i j, Commute z (e i j)) →
      T (VermaCentral.gel n 2 * z) =
        ∑ i, (T ((e i i ^ 2) * z) +
          ∑ j ∈ Finset.univ.erase i,
            ((a i : ℂ) / ((a i : ℂ) - (a j : ℂ))) * T ((e i i - e j j) * z))

theorem matrixRadialCasimir : MatrixRadialCasimirStatement n := by
  intro a ha T hT z hz
  simp only [VermaCentral.gel, pow_two, Matrix.mul_apply, VermaCentral.Gm, Matrix.of_apply,
    Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    (∑ j, T ((e i j * e j i) * z)) =
        (∑ j ∈ Finset.univ.erase i, T ((e i j * e j i) * z)) + T ((e i i * e i i) * z) :=
      (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
    _ = _ := by
      rw [add_comm]
      refine congrArg (T ((e i i * e i i) * z) + ·) (Finset.sum_congr rfl fun j hj => ?_)
      exact twistedTrace_unitU_mul_transpose a ha T hT z hz (Finset.mem_erase.mp hj).1.symm

end Langlands.Archimedean
