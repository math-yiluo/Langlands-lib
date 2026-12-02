import Langlands.JacquetLanglands.DivisionCoefficientMatchingParameters
import Langlands.JacquetLanglands.DivisionTraceIndependence

/-! # Regular pairs under an anti-isomorphism and inverse transpose -/

noncomputable section

set_option autoImplicit false

open Polynomial MulOpposite
open Langlands.CentralSimple

namespace Langlands.JacquetLanglands

universe u v

section Polynomial

variable {F D : Type u} {F' D' : Type v} [Field F] [Field F']
  [Ring D] [Ring D'] [Algebra F D] [Algebra F' D']
  (e : F ≃+* F') (a : D ≃+* D')
  (ha : ∀ s : F, a (algebraMap F D s) = algebraMap F' D' (e s))

include ha in
private theorem aeval_map_eq (x : D) (p : F[X]) :
    aeval (a x) (p.map e.toRingHom) = a (aeval x p) := by
  have hmap : (algebraMap F' D').comp e.toRingHom = a.toRingHom.comp (algebraMap F D) :=
    RingHom.ext fun s => (ha s).symm
  rw [aeval_def, eval₂_map, hmap]
  exact (hom_eval₂ p (algebraMap F D) a.toRingHom x).symm

include ha in
private theorem minpoly_map_eq (x : D) (hx : IsIntegral F x) (hx' : IsIntegral F' (a x)) :
    (minpoly F x).map e.toRingHom = minpoly F' (a x) := by
  have h₁ : minpoly F' (a x) ∣ (minpoly F x).map e.toRingHom :=
    minpoly.dvd F' (a x) (by rw [aeval_map_eq e a ha, minpoly.aeval, map_zero])
  have hsymm (s : F') : a.symm (algebraMap F' D' s) = algebraMap F D (e.symm s) := by
    rw [← a.symm_apply_apply (algebraMap F D (e.symm s)), ha, e.apply_symm_apply]
  have hzero := aeval_map_eq e.symm a.symm hsymm (a x) (minpoly F' (a x))
  have h₂ : minpoly F x ∣ (minpoly F' (a x)).map e.symm.toRingHom :=
    minpoly.dvd F x (by simpa only [a.symm_apply_apply, minpoly.aeval, map_zero] using hzero)
  have h₃ := Polynomial.map_dvd e.toRingHom h₂
  rw [Polynomial.map_map] at h₃
  have he : e.toRingHom.comp e.symm.toRingHom = RingHom.id F' := RingHom.ext e.apply_symm_apply
  rw [he, Polynomial.map_id] at h₃
  exact Polynomial.eq_of_monic_of_associated ((minpoly.monic hx).map _) (minpoly.monic hx')
    (associated_of_dvd_dvd h₃ h₁)

end Polynomial

section Regular

variable {F D : Type u} {F' D' : Type v} [Field F] [Field F'] [CharZero F]
  [DivisionRing D] [DivisionRing D'] [Algebra F D] [Algebra F' D']
  [FiniteDimensional F D] [FiniteDimensional F' D']
  [Algebra.IsCentral F D] [Algebra.IsCentral F' D']

/-- Inverse after a multiplication-reversing ring equivalence gives a group
equivalence of the unit groups. -/
def inverseAntiUnits (a : D ≃+* D'ᵐᵒᵖ) : Dˣ ≃* D'ˣ where
  toFun x :=
    { val := unop (a (↑(x⁻¹) : D))
      inv := unop (a (↑x : D))
      val_inv := by rw [← unop_mul, ← map_mul, Units.mul_inv, map_one, unop_one]
      inv_val := by rw [← unop_mul, ← map_mul, Units.inv_mul, map_one, unop_one] }
  invFun y :=
    { val := a.symm (op (↑(y⁻¹) : D'))
      inv := a.symm (op (↑y : D'))
      val_inv := by rw [← map_mul, ← op_mul, Units.mul_inv, op_one, map_one]
      inv_val := by rw [← map_mul, ← op_mul, Units.inv_mul, op_one, map_one] }
  left_inv x := Units.ext (by exact a.symm_apply_apply _)
  right_inv y := Units.ext (by exact congrArg unop (a.apply_symm_apply _))
  map_mul' x y := Units.ext (by
    change unop (a (↑((x * y)⁻¹) : D)) = unop (a (↑(x⁻¹) : D)) *
      unop (a (↑(y⁻¹) : D))
    rw [mul_inv_rev, Units.val_mul, map_mul, unop_mul])

variable {n : ℕ} (e : F ≃+* F') (a : D ≃+* D'ᵐᵒᵖ)
  (ha : ∀ s : F, a (algebraMap F D s) = algebraMap F' D'ᵐᵒᵖ (e s))

omit [CharZero F] in
include ha in
private theorem reducedCharpoly_map_anti_of_regular (x : Dˣ) (hx : IsRegular F D x)
    (hdim : reducedDegree F D = reducedDegree F' D') :
    (reducedCharpoly F D (x : D)).map e.toRingHom =
      reducedCharpoly F' D' (unop (a (x : D))) := by
  let y := unop (a (x : D))
  have hint : IsIntegral F' y := Algebra.IsIntegral.isIntegral y
  have hz : aeval (a (x : D)) (minpoly F' y) = 0 := by
    change aeval (op y) (minpoly F' y) = 0
    rw [aeval_op_apply, minpoly.aeval, op_zero]
  have hintOp : IsIntegral F' (a (x : D)) := ⟨_, minpoly.monic hint, hz⟩
  have hop : minpoly F' (a (x : D)) = minpoly F' y := by
    have h₁ : minpoly F' (a (x : D)) ∣ minpoly F' y :=
      minpoly.dvd F' _ hz
    have h₂ : minpoly F' y ∣ minpoly F' (a (x : D)) := minpoly.dvd F' _ (by
      apply op_injective
      rw [← aeval_op_apply, show op y = a (x : D) from rfl, minpoly.aeval, op_zero])
    exact Polynomial.eq_of_monic_of_associated (minpoly.monic hintOp)
      (minpoly.monic hint) (associated_of_dvd_dvd h₁ h₂)
  have hm : (reducedCharpoly F D (x : D)).map e.toRingHom = minpoly F' y := by
    rw [reducedCharpoly_eq_minpoly_of_separable F D _ hx, ← hop]
    exact minpoly_map_eq e a ha _ (Algebra.IsIntegral.isIntegral _) hintOp
  rw [hm]
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (reducedCharpoly_monic F' D' _) (minpoly.dvd F' y (CentralDivision.aeval_reducedCharpoly F' D' y))
  rw [← hm, (reducedCharpoly_monic F D _).natDegree_map, reducedCharpoly_natDegree,
    reducedCharpoly_natDegree, hdim]

include ha in
/-- A regular pair remains matched after the split inverse transpose and the
division inverse after an anti-isomorphism, with the same change of center. -/
theorem Corresponds.inverseTranspose_inverseAntiUnits (hdim : reducedDegree F D = reducedDegree F' D')
    {g : GeneralLinear n F} {x : Dˣ} (h : Corresponds F D g x) :
    Corresponds F' D'
      (Matrix.GeneralLinearGroup.map e.toRingHom (GeneralLinear.inverseTranspose n F g))
      (inverseAntiUnits a x) := by
  let g' := Matrix.GeneralLinearGroup.map e.toRingHom (GeneralLinear.inverseTranspose n F g)
  have hInv := h.inv
  have hchar : g'.val.charpoly = ((g⁻¹ : GeneralLinear n F).val.charpoly).map e.toRingHom := by
    change ((GeneralLinear.inverseTranspose n F g).val.map e.toRingHom).charpoly = _
    rw [Matrix.charpoly_map, GeneralLinear.inverseTranspose_coe, Matrix.charpoly_transpose]
  have hR := reducedCharpoly_map_anti_of_regular e a ha (x⁻¹ : Dˣ) hInv.2.1 hdim
  have hmatch : g'.val.charpoly = reducedCharpoly F' D' (↑(inverseAntiUnits a x) : D') := by
    rw [hchar, hInv.2.2]
    exact hR
  refine ⟨⟨?_, ?_⟩, ?_, hmatch⟩
  · change g'.val.charpoly.Separable
    rw [hchar]
    exact hInv.1.1.map
  · change Irreducible g'.val.charpoly
    rw [hchar]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e)).2 hInv.1.2
  · rw [IsRegular, ← hmatch, hchar]
    exact hInv.1.1.map

end Regular

end Langlands.JacquetLanglands
