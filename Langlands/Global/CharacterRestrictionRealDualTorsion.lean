import Langlands.Global.AdelicCharacterLog
import Langlands.GroupScheme.Rational.Characters
import Mathlib.GroupTheory.Torsion

/-! # Real duals under a character restriction with torsion kernel and finite cokernel -/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry

namespace Langlands.Global

section Abstract

variable {X : Type v} {Y : Type w} [AddCommGroup X] [AddCommGroup Y]

/-- A real-valued additive map vanishes on torsion elements. -/
theorem realHom_eq_zero_of_mem_torsion (l : X →+ ℝ) {x : X}
    (hx : x ∈ AddCommGroup.torsion X) : l x = 0 := by
  obtain ⟨n, hn, hnx⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  have h : (n : ℝ) * l x = 0 := by
    rw [← nsmul_eq_mul, ← map_nsmul, hnx, map_zero]
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hn.ne')

variable (r : X →+ Y)

/-- A real-valued additive map takes equal values at points with equal images
under a map with torsion kernel. -/
theorem realHom_eq_of_map_eq (hk : r.ker ≤ AddCommGroup.torsion X) (l : X →+ ℝ) {x x' : X}
    (h : r x = r x') : l x = l x' := by
  have hmem : x - x' ∈ r.ker := by
    rw [AddMonoidHom.mem_ker, map_sub, h, sub_self]
  rw [← sub_eq_zero, ← map_sub]
  exact realHom_eq_zero_of_mem_torsion l (hk hmem)

/-- A chosen preimage of the index multiple of a point. -/
def indexPreimage (y : Y) : X :=
  (AddMonoidHom.mem_range.mp (r.range.nsmul_index_mem y)).choose

theorem map_indexPreimage (y : Y) : r (indexPreimage r y) = r.range.index • y :=
  (AddMonoidHom.mem_range.mp (r.range.nsmul_index_mem y)).choose_spec

variable (hk : r.ker ≤ AddCommGroup.torsion X)

/-- The extension of a real functional along a map with torsion kernel and
finite-index range: the value at `y` is `l x / m`, where `m` is the index and
`r x = m • y`. -/
def realHomExtend (l : X →+ ℝ) : Y →+ ℝ where
  toFun y := (r.range.index : ℝ)⁻¹ * l (indexPreimage r y)
  map_zero' := by
    have h : l (indexPreimage r 0) = l 0 :=
      realHom_eq_of_map_eq r hk l (by rw [map_indexPreimage, smul_zero, map_zero])
    simp only [h, map_zero, mul_zero]
  map_add' y y' := by
    have h : l (indexPreimage r (y + y')) = l (indexPreimage r y + indexPreimage r y') :=
      realHom_eq_of_map_eq r hk l (by rw [map_indexPreimage, map_add, map_indexPreimage,
        map_indexPreimage, smul_add])
    simp only [h, map_add, mul_add]

theorem realHomExtend_apply (l : X →+ ℝ) (y : Y) :
    realHomExtend r hk l y = (r.range.index : ℝ)⁻¹ * l (indexPreimage r y) := rfl

variable [r.range.FiniteIndex]

theorem realIndex_ne_zero : (r.range.index : ℝ) ≠ 0 := by
  exact_mod_cast (AddSubgroup.FiniteIndex.index_ne_zero (H := r.range))

/-- The extension restricts back to the original functional. -/
theorem realHomExtend_comp (l : X →+ ℝ) : (realHomExtend r hk l).comp r = l := by
  apply AddMonoidHom.ext
  intro x
  have h : l (indexPreimage r (r x)) = l (r.range.index • x) :=
    realHom_eq_of_map_eq r hk l (by rw [map_indexPreimage, map_nsmul])
  rw [AddMonoidHom.comp_apply, realHomExtend_apply, h, map_nsmul, nsmul_eq_mul,
    inv_mul_cancel_left₀ (realIndex_ne_zero r)]

/-- Extending a restricted functional recovers it. -/
theorem realHomExtend_restrict (ℓ : Y →+ ℝ) : realHomExtend r hk (ℓ.comp r) = ℓ := by
  apply AddMonoidHom.ext
  intro y
  rw [realHomExtend_apply, AddMonoidHom.comp_apply, map_indexPreimage, map_nsmul, nsmul_eq_mul,
    inv_mul_cancel_left₀ (realIndex_ne_zero r)]

end Abstract

namespace AdelicGroupPoints

open Langlands.GroupScheme

variable (F : Type u) [Field F]
variable (G H : GroupScheme (Spec (CommRingCat.of F))) (i : H ⟶ G)
variable (hk : (characterRestrict i).ker ≤ AddCommGroup.torsion (rationalCharacters G))

/-- Extension of real functionals along a character restriction with torsion kernel. -/
def realCharacterDualTorsionExtend (ℓ : RealCharacterDual F G) : RealCharacterDual F H :=
  realHomExtend (characterRestrict i) hk ℓ

theorem continuous_realCharacterDualTorsionExtend :
    Continuous (realCharacterDualTorsionExtend F G H i hk) :=
  continuous_induced_rng.mpr (continuous_pi fun ψ =>
    continuous_const.mul
      (continuous_dualEval F G (indexPreimage (characterRestrict i) ψ)))

variable [(characterRestrict i).range.FiniteIndex]

/-- A character restriction with torsion kernel and finite-index range induces a
continuous real-linear isomorphism of the real duals. Its forward map is the
covariant dual map. -/
def realCharacterDualTorsionEquiv : RealCharacterDual F H ≃L[ℝ] RealCharacterDual F G where
  toLinearEquiv :=
    { realCharacterDualMap F H G i with
      invFun := realCharacterDualTorsionExtend F G H i hk
      left_inv := fun ℓ => realHomExtend_restrict (characterRestrict i) hk ℓ
      right_inv := fun ℓ => realHomExtend_comp (characterRestrict i) hk ℓ }
  continuous_toFun := continuous_realCharacterDualMap F H G i
  continuous_invFun := continuous_realCharacterDualTorsionExtend F G H i hk

@[simp] theorem realCharacterDualTorsionEquiv_apply (ℓ : RealCharacterDual F H) :
    realCharacterDualTorsionEquiv F G H i hk ℓ = realCharacterDualMap F H G i ℓ := rfl

end AdelicGroupPoints

end Langlands.Global
