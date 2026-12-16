import Langlands.Ngo.ToralRankOne
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.RingDivision

/-! # The squaring map and the discriminant in simply connected type A₁ -/

set_option autoImplicit false
noncomputable section

open Langlands.Endoscopy.Nonstandard Polynomial
open scoped TensorProduct

namespace Langlands.Ngo

section

variable (k : Type*) [Field k]

local notation "A" => toralAlgebra k ℤ
local notation "B" => toralInvariants k AOne.datum
local notation "x" => toralLinear k (1 : ℤ)

private theorem toralLinear_int (n : ℤ) : toralLinear k n = n • x := by
  have h : (1 : k) ⊗ₜ[ℤ] n = n • ((1 : k) ⊗ₜ[ℤ] (1 : ℤ)) := by
    simpa only [smul_eq_mul, mul_one, TensorProduct.mk_apply] using
      (map_zsmul (TensorProduct.mk ℤ k ℤ (1 : k)) n (1 : ℤ))
  unfold toralLinear
  rw [h, map_zsmul]

/-- The generator of the character lattice gives a polynomial coordinate. -/
private theorem aeval_toral_bijective : Function.Bijective (aeval (R := k) x) := by
  let g : A →ₐ[k] k[X] := SymmetricAlgebra.lift
    ((LinearMap.toSpanSingleton k k[X] X).comp
      (TensorProduct.AlgebraTensorModule.rid ℤ k k).toLinearMap)
  have hg : g x = X := by simp [g, toralLinear]
  have hl : g.comp (aeval x) = AlgHom.id k k[X] := by
    rw [← aeval_algHom, hg, aeval_X_left]
  have hr : (aeval x).comp g = AlgHom.id k A := by
    apply toralAlgHom_ext
    intro n
    rw [toralLinear_int k n, map_zsmul, AlgHom.comp_apply, hg, aeval_X, AlgHom.id_apply]
  exact (AlgEquiv.ofAlgHom (aeval x) g hr hl).bijective

private theorem square_mem : x ^ 2 ∈ B := by
  intro w
  have h := AOne.datum.weylGroup_apply_root w true
  change w • ((1 : ℤ) + 1) = (if AOne.datum.weylGroupToPerm w true then 2 else -2) at h
  rw [smul_add] at h
  have hs : w • (1 : ℤ) = 1 ∨ w • (1 : ℤ) = -1 := by split at h <;> omega
  rw [map_pow, toralAction_linear]
  rcases hs with pos | neg
  · rw [pos]
  · rw [neg, toralLinear_int k (-1)]
    simp

private theorem reflect_coordinate :
    toralAction k AOne.datum (RootPairing.weylGroup.ofIdx AOne.datum true) x = -x := by
  rw [toralAction_linear]
  have h : RootPairing.weylGroup.ofIdx AOne.datum true • (1 : ℤ) = -1 := by decide
  rw [h, toralLinear_int k (-1)]
  simp

/-- Multiplication by the coordinate exchanges the two summands, with a factor
of the invariant square on the new even part. -/
private theorem exists_parts (s : B) (hs : s.val = x ^ 2) (f : A) :
    ∃ p q : k[X], f = (aeval s p).val + (aeval s q).val * x := by
  obtain ⟨r, rfl⟩ := (aeval_toral_bijective k).2 f
  induction r using Polynomial.induction_on with
  | C c => exact ⟨C c, 0, by simp⟩
  | add r t hr ht =>
    obtain ⟨p, q, hpq⟩ := hr
    obtain ⟨u, v, huv⟩ := ht
    refine ⟨p + u, q + v, ?_⟩
    rw [map_add, hpq, huv, map_add, map_add, Subalgebra.coe_add, Subalgebra.coe_add]
    ring
  | monomial n c ih =>
    obtain ⟨p, q, hpq⟩ := ih
    refine ⟨q * X, p, ?_⟩
    rw [pow_succ, ← mul_assoc, map_mul, hpq, aeval_X, map_mul, aeval_X,
      Subalgebra.coe_mul, hs]
    ring

/-- Reflection recovers the two invariant coefficients uniquely. -/
private theorem parts_unique (h2 : (2 : k) ≠ 0) (a b c d : B)
    (h : a.val + b.val * x = c.val + d.val * x) : a = c ∧ b = d := by
  let e := AlgEquiv.ofBijective (aeval (R := k) x) (aeval_toral_bijective k)
  let : IsDomain A := e.symm.injective.isDomain e.symm
  have hx : x ≠ 0 := by
    simpa only [e, AlgEquiv.ofBijective_apply, aeval_X] using
      (map_ne_zero_iff e e.injective).mpr X_ne_zero
  have h2' : (2 : A) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero_iff (algebraMap k A) (FaithfulSMul.algebraMap_injective k A)).mpr h2
  let w := RootPairing.weylGroup.ofIdx AOne.datum true
  have hr := congrArg (toralAction k AOne.datum w) h
  rw [map_add, map_add, map_mul, map_mul, a.property w, b.property w,
    c.property w, d.property w, reflect_coordinate k] at hr
  have ha : a.val = c.val := by
    apply mul_left_cancel₀ h2'
    linear_combination h + hr
  rw [ha] at h
  exact ⟨Subtype.ext ha, Subtype.ext (mul_right_cancel₀ hx (add_left_cancel h))⟩

private theorem aeval_square_bijective (h2 : (2 : k) ≠ 0) (s : B) (hs : s.val = x ^ 2) :
    Function.Bijective (aeval (R := k) s) := by
  constructor
  · intro p q hpq
    apply expand_injective (R := k) (n := 2) (by decide)
    apply (aeval_toral_bijective k).1
    rw [expand_aeval, expand_aeval, ← hs]
    exact (aeval_algHom_apply (B).val s p).trans
      ((congrArg (B).val hpq).trans (aeval_algHom_apply (B).val s q).symm)
  · intro a
    obtain ⟨p, q, h⟩ := exists_parts k s hs a.val
    refine ⟨p, ?_⟩
    exact (parts_unique k h2 (aeval s p) (aeval s q) a 0 (by simpa using h.symm)).1

private theorem discriminant_eq (s : B) (hs : s.val = x ^ 2) :
    rootDiscriminant k AOne.datum = -4 * s := by
  apply Subtype.ext
  rw [rootDiscriminant_val, Fintype.prod_bool, Subalgebra.coe_mul, hs]
  change toralLinear k (2 : ℤ) * toralLinear k (-2 : ℤ) = (B).val (-4) * x ^ 2
  rw [toralLinear_int k 2, toralLinear_int k (-2)]
  simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat, map_neg, map_ofNat]
  ring

end

/-- In simply connected type A₁ the toral cover is squaring, with basis `1, x`
and discriminant a unit times the coordinate on the quotient line. -/
theorem toralRankOne : ToralRankOneStatement := by
  intro k _ h2
  let s : toralInvariants k AOne.datum := ⟨_, square_mem k⟩
  let e := AlgEquiv.ofBijective (aeval (R := k) s) (aeval_square_bijective k h2 s rfl)
  have he : e X = s := aeval_X s
  have hd := discriminant_eq k (e X) (by rw [he])
  refine ⟨⟨e, by rw [he], hd⟩, ?_, ?_⟩
  · intro f
    obtain ⟨p, q, hpq⟩ := exists_parts k s rfl f
    refine ⟨(aeval s p, aeval s q), hpq, ?_⟩
    rintro ⟨a, b⟩ h
    exact Prod.ext_iff.mpr (parts_unique k h2 a b (aeval s p) (aeval s q) (h.symm.trans hpq))
  · have h4 : IsUnit (-4 : k) := by
      rw [show (-4 : k) = -(2 * 2) by ring]
      exact ((isUnit_iff_ne_zero.mpr h2).mul (isUnit_iff_ne_zero.mpr h2)).neg
    have hu : IsUnit (-4 : toralInvariants k AOne.datum) := by
      simpa only [map_neg, map_ofNat] using h4.map (algebraMap k (toralInvariants k AOne.datum))
    rw [hd, Ideal.span_singleton_mul_left_unit hu]
    exact Ideal.isPrime_span_singleton_of_prime ((MulEquiv.prime_iff e).mpr prime_X)

end Langlands.Ngo
