import Langlands.Shimura.Unitary.Involution
import Langlands.GroupScheme.GeneralLinearDualNumber
import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # Dual numbers in similitude tensor coordinates -/

noncomputable section

open Langlands.GroupScheme
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {k S A : Type*} [CommRing k] [CommRing S] [Algebra k S] [Ring A] [Algebra k A]

private def dualNumberProd (R : Type*) [Ring R] [Algebra k R] :
    DualNumber R ≃ₗ[k] R × R where
  toFun x := (x.fst, x.snd)
  invFun x := x
  left_inv _ := TrivSqZeroExt.ext rfl rfl
  right_inv _ := Prod.ext rfl rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def dualNumberTensorLinear :
    DualNumber S ⊗[k] A ≃ₗ[k] DualNumber (S ⊗[k] A) :=
  (TensorProduct.congr (dualNumberProd (k := k) S) (LinearEquiv.refl k A)).trans
    ((TensorProduct.prodLeft k k S S A).trans (dualNumberProd (k := k) (S ⊗[k] A)).symm)

private theorem dualNumberTensorLinear_tmul (z : DualNumber S) (a : A) :
    dualNumberTensorLinear (z ⊗ₜ[k] a) = (z.fst ⊗ₜ[k] a, z.snd ⊗ₜ[k] a) := rfl

/-- Tensoring dual-number coefficients gives the dual numbers of the tensor algebra. -/
def dualNumberTensor : DualNumber S ⊗[k] A ≃ₐ[k] DualNumber (S ⊗[k] A) :=
  let e := dualNumberTensorLinear (k := k) (S := S) (A := A)
  AlgEquiv.ofLinearEquiv e (by
    change dualNumberTensorLinear (1 : DualNumber S ⊗[k] A) = 1
    rw [Algebra.TensorProduct.one_def, dualNumberTensorLinear_tmul]
    apply TrivSqZeroExt.ext
    · exact Algebra.TensorProduct.one_def.symm
    · change (0 : S) ⊗ₜ[k] (1 : A) = 0
      rw [TensorProduct.zero_tmul]) (by
    intro x y
    induction x using TensorProduct.inductionOn with
    | add x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]
    | tmul z a =>
      induction y using TensorProduct.inductionOn with
      | add y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', mul_add]
      | tmul w b =>
        dsimp only [e]
        simp only [Algebra.TensorProduct.tmul_mul_tmul, dualNumberTensorLinear_tmul]
        apply TrivSqZeroExt.ext
        · change (z.fst * w.fst) ⊗ₜ[k] (a * b) = (z.fst ⊗ₜ[k] a) * (w.fst ⊗ₜ[k] b)
          rw [Algebra.TensorProduct.tmul_mul_tmul]
        · change (z.fst * w.snd + z.snd * w.fst) ⊗ₜ[k] (a * b) =
            (z.fst ⊗ₜ[k] a) * (w.snd ⊗ₜ[k] b) + (z.snd ⊗ₜ[k] a) * (w.fst ⊗ₜ[k] b)
          rw [TensorProduct.add_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul])

@[simp] theorem dualNumberTensor_tmul (z : DualNumber S) (a : A) :
    dualNumberTensor (z ⊗ₜ[k] a) = (z.fst ⊗ₜ[k] a, z.snd ⊗ₜ[k] a) := rfl

theorem dualNumberTensor_fst (x : DualNumber S ⊗[k] A) :
    (dualNumberTensor x).fst = changeCoefficients (TrivSqZeroExt.fstHom k S S) x := by
  induction x using TensorProduct.inductionOn with
  | tmul z a => rfl
  | add x y hx hy => simp only [map_add, TrivSqZeroExt.fst_add, hx, hy]

theorem dualNumberTensor_inl (x : S ⊗[k] A) :
    dualNumberTensor (changeCoefficients (TrivSqZeroExt.inlAlgHom k S S) x) =
      TrivSqZeroExt.inl x := by
  induction x using TensorProduct.inductionOn with
  | tmul z a =>
    simp only [changeCoefficients_tmul, dualNumberTensor_tmul, TrivSqZeroExt.inlAlgHom_apply,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TensorProduct.zero_tmul]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy, TrivSqZeroExt.inl_add]

theorem dualNumberTensor_scalar (c : DualNumber S) :
    dualNumberTensor (k := k) (S := S) (A := A)
        (Algebra.TensorProduct.includeLeftRingHom (R := k) c) =
      (c.fst ⊗ₜ[k] (1 : A), c.snd ⊗ₜ[k] (1 : A)) := rfl

theorem dualNumberTensor_epsilonScale_snd (c : S) (x : DualNumber S ⊗[k] A) :
    (dualNumberTensor
      (changeCoefficients ((GeneralLinear.DualNumber.epsilonScale c).restrictScalars k) x)).snd =
      c • (dualNumberTensor x).snd := by
  induction x using TensorProduct.inductionOn with
  | tmul z a =>
    simp only [changeCoefficients_tmul, dualNumberTensor_tmul, TrivSqZeroExt.snd_mk,
      AlgHom.restrictScalars_apply, GeneralLinear.DualNumber.epsilonScale_snd]
    rfl
  | add x y hx hy => simp only [map_add, TrivSqZeroExt.snd_add, hx, hy, smul_add]

theorem dualNumberTensor_coefficient_snd {T : Type*} [CommRing T] [Algebra k T]
    (f : S →ₐ[k] T) (f' : DualNumber S →ₐ[k] DualNumber T)
    (h : ∀ z, (f' z).snd = f z.snd) (x : DualNumber S ⊗[k] A) :
    (dualNumberTensor (changeCoefficients f' x)).snd =
      changeCoefficients f (dualNumberTensor x).snd := by
  induction x using TensorProduct.inductionOn with
  | tmul z a =>
    change (f' z).snd ⊗ₜ[k] a = f z.snd ⊗ₜ[k] a
    rw [h]
  | add z w hz hw => simp only [map_add, TrivSqZeroExt.snd_add, hz, hw]

theorem dualNumberTensor_involution (σ : AlgebraInvolution k A) (x : DualNumber S ⊗[k] A) :
    dualNumberTensor (σ.baseChange (DualNumber S) x) =
      (σ.baseChange S (dualNumberTensor x).fst, σ.baseChange S (dualNumberTensor x).snd) := by
  induction x using TensorProduct.inductionOn with
  | tmul z a => rfl
  | add x y hx hy =>
    apply TrivSqZeroExt.ext
    · rw [map_add, map_add, TrivSqZeroExt.fst_add, hx, hy]
      simp only [TrivSqZeroExt.fst_mk, map_add, TrivSqZeroExt.fst_add]
    · rw [map_add, map_add, TrivSqZeroExt.snd_add, hx, hy]
      simp only [TrivSqZeroExt.snd_mk, map_add, TrivSqZeroExt.snd_add]

end Langlands.Shimura.AlgebraInvolution
