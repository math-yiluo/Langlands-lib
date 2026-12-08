import Langlands.Global.RationalAdelicLattice
import Mathlib.Data.Int.Order.Units

/-! # Gram determinants under integral finite adelic congruence -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.RationalLattice

local notation "Af" => FiniteAdeles ℚ
local notation "Zf" => integralFiniteAdeles ℚ
local notation "diag" => algebraMap ℚ Af

private theorem abs_rat_eq_of_mul_integralUnit {x y : ℚ} {u u' : Af}
    (hu : u ∈ Zf) (hu' : u' ∈ Zf) (hunit : u * u' = 1) (h : diag y = diag x * u) :
    |y| = |x| := by
  let v : FinitePlace ℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩
  let : Nontrivial Af := (RestrictedProduct.evalRingHom (FiniteCompletion ℚ) v).domain_nontrivial
  by_cases hx : x = 0
  · have hy : y = 0 := (diag).injective (by simpa only [hx, map_zero, zero_mul] using h)
    rw [hx, hy]
  have hxinv : diag x * diag x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  let q := y * x⁻¹
  have hq : diag q = u := by
    change diag (y * x⁻¹) = u
    rw [map_mul, h, mul_comm (diag x) u, mul_assoc, hxinv, mul_one]
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hq
    rw [← hq, zero_mul] at hunit
    exact zero_ne_one hunit
  have hqi : diag q⁻¹ = u' := by
    calc
      diag q⁻¹ = diag q⁻¹ * (u * u') := by rw [hunit, mul_one]
      _ = (diag q⁻¹ * diag q) * u' := by rw [hq, mul_assoc]
      _ = u' := by rw [← map_mul, inv_mul_cancel₀ hq0, map_one, one_mul]
  obtain ⟨z, hz⟩ := exists_intCast_eq_of_mem_integralFiniteAdeles (hq.symm ▸ hu)
  obtain ⟨z', hz'⟩ := exists_intCast_eq_of_mem_integralFiniteAdeles (hqi.symm ▸ hu')
  have hzz' : z * z' = 1 := by
    apply (Int.cast_injective (α := ℚ))
    rw [Int.cast_mul, hz, hz', mul_inv_cancel₀ hq0, Int.cast_one]
  have hzunit : IsUnit z := isUnit_iff_exists_inv.mpr ⟨z', hzz'⟩
  calc
    |y| = |q * x| := by rw [show q * x = y from by dsimp [q]; rw [mul_assoc, inv_mul_cancel₀ hx, mul_one]]
    _ = |(z : ℚ)| * |x| := by rw [hz, abs_mul]
    _ = |x| := by rw [← Int.cast_abs, Int.isUnit_iff_abs_eq.mp hzunit, Int.cast_one, one_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem det_mem_integral {M : Matrix ι ι Af} (hM : IsIntegral M) : M.det ∈ Zf := by
  let integralMatrix : Matrix ι ι Zf := fun i j => ⟨M i j, hM i j⟩
  have he : (Zf).subtype integralMatrix.det = M.det := by
    rw [RingHom.map_det]
    rfl
  exact he ▸ integralMatrix.det.property

/-- Integral inverse basis changes at all finite places preserve the absolute
Gram determinant of two rational forms whose scalar extensions are congruent. -/
theorem abs_det_eq_of_integral_congruence (G G' : Matrix ι ι ℚ) (U V : Matrix ι ι Af)
    (hU : IsIntegral U) (hV : IsIntegral V) (hUV : U * V = 1)
    (hG : G'.map diag = U.transpose * G.map diag * U) :
    |G'.det| = |G.det| := by
  have hunit : U.det * V.det = 1 := by rw [← Matrix.det_mul, hUV, Matrix.det_one]
  have hunitSq : U.det ^ 2 * V.det ^ 2 = 1 := by rw [← mul_pow, hunit, one_pow]
  have hdet : diag G'.det = diag G.det * U.det ^ 2 := by
    calc
      diag G'.det = (G'.map diag).det := (diag).map_det _
      _ = U.det * (G.map diag).det * U.det := by
        rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      _ = U.det * diag G.det * U.det := congrArg (fun c => U.det * c * U.det) ((diag).map_det _).symm
      _ = diag G.det * U.det ^ 2 := by ring
  exact abs_rat_eq_of_mul_integralUnit (pow_mem (det_mem_integral hU) 2)
    (pow_mem (det_mem_integral hV) 2) hunitSq hdet

end Langlands.Global.RationalLattice
