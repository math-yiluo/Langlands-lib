import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! # Diagonal factors that move an integral vector into an ideal -/

noncomputable section

universe u

open scoped ValuativeRel Matrix

namespace Langlands.GroupScheme

set_option autoImplicit false

/-- Let `P` be an invertible matrix over `R` and `D = diag(d)` with entries in
an `R`-algebra `A`. If `P D u` has all coordinates in the image of an ideal `I`,
then `d j` lies in the image of `I` for every coordinate `j` at which `u` is a unit. -/
theorem exists_mem_ideal_of_mulVec_diagonal {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {n : Type*} [Fintype n] [DecidableEq n] (I : Ideal R) (P : Matrix.GeneralLinearGroup n R)
    (d : n → A) (u : n → R)
    (h : ∀ i, ∃ m ∈ I, ((P : Matrix n n R).map (algebraMap R A) *ᵥ
        (Matrix.diagonal d *ᵥ fun r => algebraMap R A (u r))) i = algebraMap R A m)
    (j : n) (hj : IsUnit (u j)) : ∃ m ∈ I, d j = algebraMap R A m := by
  choose y hyI hy using h
  let Q : Matrix n n R := ((P⁻¹ : Matrix.GeneralLinearGroup n R) : Matrix n n R)
  have h1 : (P : Matrix n n R).map (algebraMap R A) *ᵥ
      (Matrix.diagonal d *ᵥ fun r => algebraMap R A (u r)) =
        fun i => algebraMap R A (y i) := funext hy
  have h2 := congrArg (fun z => Q.map (algebraMap R A) *ᵥ z) h1
  rw [Matrix.mulVec_mulVec] at h2
  have hQP : Q.map (algebraMap R A) * (P : Matrix n n R).map (algebraMap R A) = 1 := by
    rw [← Matrix.map_mul, show Q * (P : Matrix n n R) = 1 from by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one], Matrix.map_one _ (map_zero _)
      (map_one _)]
  rw [hQP, Matrix.one_mulVec] at h2
  have hj' := congrFun h2 j
  have hmap : (Q.map (algebraMap R A) *ᵥ fun i => algebraMap R A (y i)) j =
      algebraMap R A ((Q *ᵥ y) j) := (RingHom.map_mulVec (algebraMap R A) Q y j).symm
  rw [Matrix.mulVec_diagonal, hmap] at hj'
  have hz : (Q *ᵥ y) j ∈ I := by
    simp only [Matrix.mulVec, dotProduct]
    exact Submodule.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (hyI k)
  refine ⟨(Q *ᵥ y) j * ↑hj.unit⁻¹, Ideal.mul_mem_right _ _ hz, ?_⟩
  rw [map_mul, ← hj', mul_assoc, ← map_mul, IsUnit.mul_val_inv, map_one, mul_one]

section LocalField

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The normalized order of a nonzero element of a nonarchimedean local field,
with values in `Multiplicative ℤ`: it is positive on the maximal ideal. -/
def localFieldOrder : Fˣ →* Multiplicative ℤ :=
  ((WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F).toMonoidHom)).comp
    (Units.map (ValuativeRel.valuation F).toMonoidHom))⁻¹

variable {F}

/-- Nonzero elements of the maximal ideal have order at least one. -/
theorem one_le_localFieldOrder {x : Fˣ} {m : 𝒪[F]} (hm : m ∈ IsLocalRing.maximalIdeal 𝒪[F])
    (hx : (x : F) = m) : 1 ≤ Multiplicative.toAdd (localFieldOrder F x) := by
  have hlt : ValuativeRel.valuation F (x : F) < 1 := by
    rw [hx]
    exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp
      ((IsLocalRing.mem_maximalIdeal m).mp hm)
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have h2 : e (ValuativeRel.valuation F (x : F)) < 1 := by
    rw [← map_one e]
    exact e.strictMono hlt
  let y := WithZero.unitsWithZeroEquiv
    (Units.map e.toMonoidHom (Units.map (ValuativeRel.valuation F).toMonoidHom x))
  have hy : ((y : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) < 1 := by
    rw [WithZero.coe_unitsWithZeroEquiv_eq_units_val]
    exact h2
  have hy' : y < 1 := WithZero.coe_lt_coe.mp hy
  change 1 ≤ Multiplicative.toAdd y⁻¹
  rw [toAdd_inv]
  have hy'' : Multiplicative.toAdd y < 0 := hy'
  omega

end LocalField

end Langlands.GroupScheme
