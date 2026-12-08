import Langlands.Representation.Archimedean.LowerVermaCentral

/-! # Diagonal twisted evaluation of matrix trace powers -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open Finset

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The first-order recursion on diagonal entries of the matrix powers. -/
def matrixRadialTraceStep (b : Fin n → Fin n → R) (D : Fin n → R → R)
    (F : Fin n → R) (i : Fin n) : R :=
  D i (F i) + ∑ j ∈ univ.erase i, b i j * (F i - F j)

variable [Algebra ℂ R]

local notation "U" => VermaGL.glU n
local notation "e" => VermaGL.unitU n
local notation "G" => VermaCentral.Gm n

private theorem unitU_comm_Gm_pow_transpose (r : ℕ) (i j : Fin n) :
    e i j * (G ^ r) j i - (G ^ r) j i * e i j = (G ^ r) i i - (G ^ r) j j := by
  have h := LinearMap.congr_fun
    (ComplexJacquetFinite.comm_pow (VermaCentral.isGlFamily_eL n) r i j j i) 1
  simpa only [LinearMap.sub_apply, Module.End.mul_apply, VermaCentral.eL_pow_apply,
    VermaCentral.eL, LinearMap.mulLeft_apply, mul_one, ite_true] using h

private theorem twistedTrace_unitU_mul_Gm_pow_transpose
    (a : Fin n → R) (b : Fin n → Fin n → R)
    (ha : ∀ i j, i ≠ j → IsUnit (a i - a j))
    (hb : ∀ i j, i ≠ j → b i j * (a i - a j) = a i)
    (T : U →ₗ[ℂ] R) (hT : ∀ i j v, a j * T (e i j * v) = a i * T (v * e i j))
    (z : U) (hz : ∀ i j, Commute z (e i j)) (r : ℕ) {i j : Fin n} (hij : i ≠ j) :
    T ((e i j * (G ^ r) j i) * z) =
      b i j * (T ((G ^ r) i i * z) - T ((G ^ r) j j * z)) := by
  have htwist : a j * T ((e i j * (G ^ r) j i) * z) =
      a i * T (((G ^ r) j i * e i j) * z) := by
    simpa only [mul_assoc, (hz i j).eq] using hT i j ((G ^ r) j i * z)
  have hdiff : T ((e i j * (G ^ r) j i) * z) - T (((G ^ r) j i * e i j) * z) =
      T ((G ^ r) i i * z) - T ((G ^ r) j j * z) := by
    rw [← map_sub, ← sub_mul, unitU_comm_Gm_pow_transpose, sub_mul, map_sub]
  apply (ha i j hij).mul_left_inj.mp
  rw [mul_right_comm (b i j), hb i j hij]
  linear_combination a i * hdiff - htwist

variable (n) in
/-- Under diagonal twisted evaluation, the diagonal entries of successive
matrix powers are related by `matrixRadialTraceStep`. -/
def MatrixRadialTraceRecursionStatement : Prop :=
  ∀ (a : Fin n → R) (b : Fin n → Fin n → R),
    (∀ i j, i ≠ j → IsUnit (a i - a j)) →
    (∀ i j, i ≠ j → b i j * (a i - a j) = a i) →
    ∀ (T : U →ₗ[ℂ] R) (D : Fin n → R → R),
      (∀ i j v, a j * T (e i j * v) = a i * T (v * e i j)) →
      (∀ i v, T (e i i * v) = D i (T v)) →
      ∀ (z : U), (∀ i j, Commute z (e i j)) →
        ∀ r : ℕ, (fun i => T ((G ^ (r + 1)) i i * z)) =
          matrixRadialTraceStep b D (fun i => T ((G ^ r) i i * z))

theorem matrixRadialTraceRecursion : MatrixRadialTraceRecursionStatement (R := R) n := by
  intro a b ha hb T D hT hdiag z hz r
  ext i
  rw [pow_succ', Matrix.mul_apply, sum_mul, map_sum,
    ← sum_erase_add univ _ (mem_univ i), matrixRadialTraceStep, add_comm]
  change T (e i i * (G ^ r) i i * z) + _ = D i _ + _
  rw [mul_assoc, hdiag]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  exact twistedTrace_unitU_mul_Gm_pow_transpose a b ha hb T hT z hz r (mem_erase.mp hj).1.symm

end Langlands.Archimedean
