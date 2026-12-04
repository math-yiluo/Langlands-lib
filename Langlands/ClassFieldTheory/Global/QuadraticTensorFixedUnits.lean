import Langlands.Algebra.CentralSimple.LandherrTensorQuadratic
import Langlands.ClassFieldTheory.Global.QuadraticTensorUnitConjugation

/-! # The fixed units of a quadratic tensor algebra -/

noncomputable section

open NumberField
open scoped TensorProduct

namespace Langlands.ClassFieldTheory.Global.TensorUnitShapiro

open Langlands.CentralSimple.Landherr

universe u

variable {K L R : Type u} [Field K] [CharZero K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L] [CommRing R] [Algebra K R]


private theorem conjugation_eq_tensorConj (z : (L ⊗[K] R)) : (quadraticTensorConjugation (F := K) (B := L) (S := R)) z = tensorConj K L R z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => rfl
  | add z w hz hw => simp only [map_add, hz, hw]

private theorem includeRight_injective : Function.Injective (Algebra.TensorProduct.includeRight : R →ₐ[K] L ⊗[K] R) := by
  intro p q hpq
  change (1 : L) ⊗ₜ[K] p = (1 : L) ⊗ₜ[K] q at hpq
  rw [one_tmul_eq_qm, one_tmul_eq_qm] at hpq
  exact (qm_injective K L R hpq).1

/-- Scalar extension injects the units of the scalar algebra into the tensor units. -/
theorem scalarTensorUnit_injective :
    Function.Injective (scalarTensorUnit (F := K) (B := L) (S := R)) :=
  Units.map_injective includeRight_injective

/-- In the scalar extension of the quadratic field, conjugation fixes precisely
the image of the scalar algebra. -/
theorem quadraticTensorConjugation_eq_self_iff (z : (L ⊗[K] R)) :
    (quadraticTensorConjugation (F := K) (B := L) (S := R)) z = z ↔ ∃ r : R, (Algebra.TensorProduct.includeRight : R →ₐ[K] L ⊗[K] R) r = z := by
  constructor
  · intro hz
    rw [conjugation_eq_tensorConj] at hz
    obtain ⟨p, q, rfl⟩ := exists_eq_qm K L R z
    rw [tensorConj_qm] at hz
    have hq := (qm_injective K L R hz).2
    have htwo : IsUnit (2 : R) := by
      simpa only [map_ofNat] using ((isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : K) ≠ 0)).map
        (algebraMap K R))
    have hq0 : q = 0 := htwo.mul_left_cancel (by
      rw [mul_zero, two_mul]
      exact neg_eq_iff_add_eq_zero.mp hq)
    rw [hq0]
    exact ⟨p, one_tmul_eq_qm K L R p⟩
  · rintro ⟨r, rfl⟩
    change (quadraticTensorConjugation (F := K) (B := L) (S := R)) ((1 : L) ⊗ₜ[K] r) = (1 : L) ⊗ₜ[K] r
    rw [quadraticTensorConjugation_tmul, map_one]

/-- A fixed unit of the quadratic tensor algebra descends uniquely to a unit
of the scalar algebra. -/
theorem existsUnique_scalarTensorUnit_of_fixed (x : (L ⊗[K] R)ˣ)
    (hx : quadraticTensorUnitConjugation x = x) :
    ∃! y : Rˣ, scalarTensorUnit (F := K) (B := L) y = x := by
  have hxinv : quadraticTensorUnitConjugation x⁻¹ = x⁻¹ := by rw [map_inv, hx]
  obtain ⟨p, hp⟩ := (quadraticTensorConjugation_eq_self_iff x.val).mp (congrArg Units.val hx)
  obtain ⟨q, hq⟩ :=
    (quadraticTensorConjugation_eq_self_iff (x⁻¹ : (L ⊗[K] R)ˣ).val).mp (congrArg Units.val hxinv)
  have hpq : p * q = 1 := includeRight_injective (K := K) (L := L) (R := R) (by
    rw [map_mul, hp, hq, map_one, Units.mul_inv])
  let u := Units.mkOfMulEqOne p q hpq
  refine ⟨u, Units.ext hp, fun y hy => ?_⟩
  apply Units.ext
  apply includeRight_injective (K := K) (L := L) (R := R)
  exact (congrArg Units.val hy).trans hp.symm

/-- The subgroup fixed by the extended conjugation of the quadratic field. -/
def quadraticTensorFixedUnitGroup : Subgroup (L ⊗[K] R)ˣ where
  carrier := {x | quadraticTensorUnitConjugation x = x}
  one_mem' := map_one _
  mul_mem' {x y} hx hy := by
    change quadraticTensorUnitConjugation (x * y) = x * y
    rw [map_mul, show quadraticTensorUnitConjugation x = x from hx,
      show quadraticTensorUnitConjugation y = y from hy]
  inv_mem' {x} hx := by
    change quadraticTensorUnitConjugation x⁻¹ = x⁻¹
    rw [map_inv, show quadraticTensorUnitConjugation x = x from hx]

/-- Scalar units identify with the fixed subgroup of the quadratic tensor unit group. -/
def quadraticTensorFixedUnitEquiv : Rˣ ≃* quadraticTensorFixedUnitGroup
    (K := K) (L := L) (R := R) := by
  let j := scalarTensorUnit (F := K) (B := L) (S := R)
  let f := j.codRestrict (quadraticTensorFixedUnitGroup (K := K) (L := L) (R := R)) fun x => by
    change quadraticTensorUnitConjugation (j x) = j x
    apply Units.ext
    apply (quadraticTensorConjugation_eq_self_iff (j x).val).mpr
    exact ⟨x.val, rfl⟩
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    exact scalarTensorUnit_injective (congrArg Subtype.val he)
  · intro x
    obtain ⟨y, hy, -⟩ := existsUnique_scalarTensorUnit_of_fixed x.val x.2
    exact ⟨y, Subtype.ext hy⟩

end Langlands.ClassFieldTheory.Global.TensorUnitShapiro
