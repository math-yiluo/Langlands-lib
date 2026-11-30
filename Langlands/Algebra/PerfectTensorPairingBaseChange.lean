import Langlands.Algebra.PerfectTensorPairing

/-! # Scalar extension of pairings from perfect tensors -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra

variable {R S M N M' N' : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']
  (e : S ⊗[R] M ≃ₗ[S] M') (f : S ⊗[R] N ≃ₗ[S] N')

/-- Transport the scalar extension of a tensor to the given modules over the new ring. -/
def extendPairingTensor (t : M ⊗[R] N) : M' ⊗[S] N' :=
  TensorProduct.congr e f (TensorProduct.AlgebraTensorModule.distribBaseChange R S M N ((1 : S) ⊗ₜ[R] t))

@[simp]
lemma extendPairingTensor_tmul (x : M) (z : N) :
    extendPairingTensor e f (x ⊗ₜ[R] z) = e ((1 : S) ⊗ₜ[R] x) ⊗ₜ[S] f ((1 : S) ⊗ₜ[R] z) := rfl

lemma extendPairingTensor_add (t u : M ⊗[R] N) :
    extendPairingTensor e f (t + u) = extendPairingTensor e f t + extendPairingTensor e f u := by
  rw [extendPairingTensor, TensorProduct.tmul_add, map_add, map_add]
  rfl

/-- Extend a functional by scalars and express it on the chosen scalar-extension module. -/
def extendFunctional (φ : Module.Dual R M) : Module.Dual S M' :=
  (TensorProduct.AlgebraTensorModule.rid R S S).toLinearMap.comp ((φ.baseChange S).comp e.symm.toLinearMap)

@[simp]
lemma extendFunctional_one_tmul (φ : Module.Dual R M) (x : M) :
    extendFunctional e φ (e ((1 : S) ⊗ₜ[R] x)) = algebraMap R S (φ x) := by
  change TensorProduct.AlgebraTensorModule.rid R S S
    (φ.baseChange S (e.symm (e ((1 : S) ⊗ₜ[R] x)))) = _
  rw [LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul,
    TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]

private lemma one_tmul_smul (a : R) (x : N) :
    ((1 : S) ⊗ₜ[R] (a • x)) = (algebraMap R S a) • ((1 : S) ⊗ₜ[R] x) := by
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one,
    TensorProduct.smul_tmul' (algebraMap R S a), smul_eq_mul, mul_one]

/-- Contraction and evaluation commute with the scalar extension in both factors. -/
lemma tensorContraction_extendPairingTensor (t : M ⊗[R] N) (φ : Module.Dual R M) :
    tensorContraction (extendPairingTensor e f t) (extendFunctional e φ) =
      f ((1 : S) ⊗ₜ[R] tensorContraction t φ) := by
  induction t using TensorProduct.inductionOn with
  | tmul x z =>
    rw [extendPairingTensor_tmul, tensorContraction_tmul, extendFunctional_one_tmul,
      tensorContraction_tmul, one_tmul_smul, map_smul]
  | add t u ht hu =>
    simp only [extendPairingTensor_add, map_add, LinearMap.add_apply, TensorProduct.tmul_add, ht, hu]

/-- The inverse tensor pairings have the same evaluations after scalar extension
when the transport equivalences commute with the chosen scalar comparisons. -/
lemma inverseTensorPairing_baseChange (t : M ⊗[R] N)
    (ht : Function.Bijective (tensorContraction t)) (L : N ≃ₗ[R] M)
    (ht' : Function.Bijective (tensorContraction (extendPairingTensor e f t))) (L' : N' ≃ₗ[S] M')
    (hL : ∀ z, L' (f ((1 : S) ⊗ₜ[R] z)) = e ((1 : S) ⊗ₜ[R] L z)) (x y : M) :
    inverseTensorPairing (extendPairingTensor e f t) ht' L' (e ((1 : S) ⊗ₜ[R] x)) (e ((1 : S) ⊗ₜ[R] y)) =
      algebraMap R S (inverseTensorPairing t ht L x y) := by
  rw [← extendFunctional_one_tmul e (inverseTensorPairing t ht L x) y]
  congr 1
  apply ht'.1
  rw [tensorContraction_inverseTensorPairing, tensorContraction_extendPairingTensor,
    tensorContraction_inverseTensorPairing]
  apply L'.injective
  rw [LinearEquiv.apply_symm_apply, hL, LinearEquiv.apply_symm_apply]

end Langlands.Algebra
