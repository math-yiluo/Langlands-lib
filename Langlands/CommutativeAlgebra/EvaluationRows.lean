import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # Discriminant comparison by evaluation of lattices -/

noncomputable section
set_option autoImplicit false

universe u v w t z

open Module

namespace Langlands.CommutativeAlgebra

variable {R : Type u} [CommRing R] {S : Type t} [CommRing S] [Algebra R S]
  {M : Type v} [AddCommGroup M] [Module R M] {N : Type w} [AddCommGroup N] [Module R N]
  {ι : Type z} [Fintype ι] [DecidableEq ι]

/-- Rows are the coordinates obtained by evaluating the vectors of a basis. -/
def evaluationRows (b : Basis ι R M) (E : M →ₗ[R] (ι → S)) : Matrix ι ι S :=
  Matrix.of fun i j => E (b i) j

theorem evaluationRows_comp (b : Basis ι R M) (c : Basis ι R N)
    (f : M →ₗ[R] N) (E : N →ₗ[R] (ι → S)) :
    evaluationRows b (E.comp f) =
      ((algebraMap R S).mapMatrix (LinearMap.toMatrix b c f)).transpose * evaluationRows c E := by
  ext i j
  simp only [evaluationRows, Matrix.of_apply, LinearMap.comp_apply, Matrix.mul_apply,
    Matrix.transpose_apply, RingHom.mapMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
  have h := congrFun (congrArg E (c.sum_repr (f (b i)))) j
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply] at h
  simpa only [Algebra.smul_def] using h.symm

theorem det_evaluationRows_comp (b : Basis ι R M) (c : Basis ι R N)
    (f : M →ₗ[R] N) (E : N →ₗ[R] (ι → S)) :
    (evaluationRows b (E.comp f)).det =
      algebraMap R S (LinearMap.toMatrix b c f).det * (evaluationRows c E).det := by
  rw [evaluationRows_comp b c, Matrix.det_mul, Matrix.det_transpose, RingHom.map_det]

theorem injective_of_det_toMatrix_ne_zero [NoZeroDivisors R]
    (b : Basis ι R M) (c : Basis ι R N) (f : M →ₗ[R] N)
    (hf : (LinearMap.toMatrix b c f).det ≠ 0) : Function.Injective f := by
  intro x y hxy
  apply b.ext_elem_iff.mpr
  exact congrFun (Matrix.mulVec_injective_of_det_ne_zero hf
    (show (LinearMap.toMatrix b c f).mulVec (b.repr x) =
      (LinearMap.toMatrix b c f).mulVec (b.repr y) by
        rw [LinearMap.toMatrix_mulVec_repr, LinearMap.toMatrix_mulVec_repr, hxy]))

section Disc

open PowerSeries

variable {K : Type u} [Field K] [Module (PowerSeries K) M] [Module (PowerSeries K) N]
  [Algebra (PowerSeries K) S]

/-- If the squared determinants on the source and target evaluate to the discriminant
and the conductor power up to units from the disc, the map is injective and its
squared determinant accounts for the difference of their orders. -/
theorem order_of_evaluationRows
    (b : Basis ι (PowerSeries K) M) (c : Basis ι (PowerSeries K) N)
    (f : M →ₗ[PowerSeries K] N) (E : N →ₗ[PowerSeries K] (ι → S))
    (hS : Function.Injective (algebraMap (PowerSeries K) S))
    {D : PowerSeries K} (hD : D ≠ 0) {m : ℕ} {u v : PowerSeries K} (hu : IsUnit u) (hv : IsUnit v)
    (hs : (evaluationRows b (E.comp f)).det ^ 2 = algebraMap (PowerSeries K) S (u * D))
    (ht : (evaluationRows c E).det ^ 2 = algebraMap (PowerSeries K) S (v * X ^ m)) :
    Function.Injective f ∧ 2 • (LinearMap.toMatrix b c f).det.order + (m : ℕ∞) = D.order := by
  have h : (LinearMap.toMatrix b c f).det ^ 2 * (v * X ^ m) = u * D := by
    apply hS
    rw [map_mul, map_pow, ← ht, ← mul_pow, ← det_evaluationRows_comp, hs]
  constructor
  · apply injective_of_det_toMatrix_ne_zero b c
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul] at h
    exact mul_ne_zero hu.ne_zero hD h.symm
  · have ho := congrArg order h
    rwa [order_mul, order_pow, order_mul, order_zero_of_isUnit hv, zero_add,
      order_X_pow, order_mul, order_zero_of_isUnit hu, zero_add] at ho

end Disc
end Langlands.CommutativeAlgebra
