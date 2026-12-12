import Langlands.Algebra.HarishChandra.RootReflectionGroupFiniteProof
import Mathlib.Algebra.Algebra.Tower
import Mathlib.Analysis.Complex.Basic

/-! # Module actions and nilpotent adjoint exponentials -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra

private theorem exp_op {A : Type*} [Ring A] [Module ℚ A] (a : A) (ha : IsNilpotent a) :
    IsNilpotent.exp (MulOpposite.op a) = MulOpposite.op (IsNilpotent.exp a) := by
  obtain ⟨n, hn⟩ := ha
  have ho : MulOpposite.op a ^ n = 0 := by rw [← MulOpposite.op_pow, hn, MulOpposite.op_zero]
  rw [IsNilpotent.exp_eq_sum ho, IsNilpotent.exp_eq_sum hn]
  change _ = MulOpposite.opAddEquiv (∑ i ∈ Finset.range n, _)
  rw [map_sum]
  simp only [MulOpposite.opAddEquiv_apply, MulOpposite.op_smul, MulOpposite.op_pow]

private theorem nilpotent_ad_exp_apply {A : Type*} [Ring A] [Algebra ℂ A]
    (a : A) (ha : IsNilpotent a) :
    letI : Module ℚ A := Module.compHom A (algebraMap ℚ ℂ)
    IsNilpotent (ad ℂ A a) ∧ ∀ b : A,
      IsNilpotent.exp (ad ℂ A a) b = IsNilpotent.exp a * b * IsNilpotent.exp (-a) := by
  let _ : Module ℚ A := Module.compHom A (algebraMap ℚ ℂ)
  let l : A →ₐ[ℂ] Module.End ℂ A := Algebra.lmul ℂ A
  let r : Aᵐᵒᵖ →ₐ[ℂ] Module.End ℂ A := Algebra.lsmul ℂ ℂ A
  have hD : ad ℂ A a = l a + r (MulOpposite.op (-a)) := by
    ext b
    change a * b - b * a = a * b + b * (-a)
    rw [mul_neg, sub_eq_add_neg]
  have hcomm : Commute (l a) (r (MulOpposite.op (-a))) :=
    LinearMap.ext fun b => (mul_assoc a b (-a)).symm
  have hn : IsNilpotent (MulOpposite.op (-a)) := by
    obtain ⟨n, hz⟩ := ha.neg
    exact ⟨n, by rw [← MulOpposite.op_pow, hz, MulOpposite.op_zero]⟩
  have hnl := ha.map l
  have hnr := hn.map r
  refine ⟨?_, fun b => ?_⟩
  · rw [hD]
    exact hcomm.isNilpotent_add hnl hnr
  · rw [hD, IsNilpotent.exp_add_of_commute hcomm hnl hnr, ← IsNilpotent.map_exp ha l,
      ← IsNilpotent.map_exp hn r, exp_op _ ha.neg]
    exact (mul_assoc _ _ _).symm

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L] [AddCommGroup V] [Module ℂ V]

/-- Exponentiation of a nilpotent module endomorphism as an invertible linear map. -/
def nilpotentModuleExp (a : Module.End ℂ V) (ha : IsNilpotent a) : V ≃ₗ[ℂ] V := by
  letI : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
  exact
    { toLinearMap := IsNilpotent.exp a
      invFun := ⇑(IsNilpotent.exp (-a) : Module.End ℂ V)
      left_inv := LinearMap.congr_fun (IsNilpotent.exp_neg_mul_exp_self ha)
      right_inv := LinearMap.congr_fun (IsNilpotent.exp_mul_exp_neg_self ha) }

/-- The module exponential intertwines the action with the action twisted by
the corresponding adjoint exponential. -/
theorem nilpotentModuleExp_intertwines (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (x : L)
    (hx : IsNilpotent (ad ℂ L x)) (hdx : IsNilpotent (d x)) (y : L) (v : V) :
    d (nilpotentAdjointExp x hx y) (nilpotentModuleExp (d x) hdx v) =
      nilpotentModuleExp (d x) hdx (d y v) := by
  let _ : Module ℚ L := Module.compHom L (algebraMap ℚ ℂ)
  let _ : Module ℚ (Module.End ℂ V) := Module.compHom _ (algebraMap ℚ ℂ)
  obtain ⟨hn, heq⟩ := nilpotent_ad_exp_apply (d x) hdx
  have hcomm : (ad ℂ (Module.End ℂ V) (d x)).comp d.toLinearMap =
      d.toLinearMap.comp (ad ℂ L x) := LinearMap.ext fun y' => (d.map_lie x y').symm
  have h := LinearMap.congr_fun (Module.End.commute_exp_left_of_commute hx hn hcomm) y
  change IsNilpotent.exp (ad ℂ (Module.End ℂ V) (d x)) (d y) =
    d (IsNilpotent.exp (ad ℂ L x) y) at h
  rw [← nilpotentAdjointExp_apply x hx, heq] at h
  have hop : d (nilpotentAdjointExp x hx y) * IsNilpotent.exp (d x) =
      IsNilpotent.exp (d x) * d y := by
    rw [← h, mul_assoc, IsNilpotent.exp_neg_mul_exp_self hdx, mul_one]
  exact LinearMap.congr_fun hop v

end Langlands.Algebra.HarishChandra
