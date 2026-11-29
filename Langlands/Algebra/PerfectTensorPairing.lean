import Mathlib.LinearAlgebra.Contraction

/-! # Pairings from invertible tensor contractions -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra

variable {R M N M' N' : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- A tensor in `M ⊗ N` contracts a functional on `M` to an element of `N`. -/
def tensorContraction : M ⊗[R] N →ₗ[R] (Module.Dual R M →ₗ[R] N) :=
  (dualTensorHom R (Module.Dual R M) N).comp ((Module.Dual.eval R M).rTensor N)

@[simp]
lemma tensorContraction_tmul (x : M) (y : N) (φ : Module.Dual R M) :
    tensorContraction (x ⊗ₜ[R] y) φ = φ x • y := by
  rw [tensorContraction, LinearMap.comp_apply, LinearMap.rTensor_tmul, dualTensorHom_apply]
  rfl

/-- Contracting a tensor after applying two linear maps applies the transpose
on the first factor and the original map on the second factor. -/
lemma tensorContraction_map (f : M →ₗ[R] M') (g : N →ₗ[R] N') (t : M ⊗[R] N)
    (φ : Module.Dual R M') :
    tensorContraction (TensorProduct.map f g t) φ = g (tensorContraction t (f.dualMap φ)) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu]

lemma tensorContraction_flip (t : M ⊗[R] N) (φ : Module.Dual R M) (ψ : Module.Dual R N) :
    φ (tensorContraction (TensorProduct.comm R M N t) ψ) = ψ (tensorContraction t φ) := by
  induction t using TensorProduct.inductionOn with
  | tmul x y => simp [smul_eq_mul, mul_comm]
  | add t u ht hu => simp only [map_add, LinearMap.add_apply, ht, hu]

variable (t : M ⊗[R] N)
  (ht : Function.Bijective (tensorContraction t)) (L : N ≃ₗ[R] M)

/-- A perfect tensor identifies its second factor with the dual of its first. -/
def inverseTensorDuality : N ≃ₗ[R] Module.Dual R M :=
  (LinearEquiv.ofBijective (tensorContraction t) ht).symm

@[simp]
lemma tensorContraction_inverseTensorDuality (z : N) :
    tensorContraction t (inverseTensorDuality t ht z) = z :=
  (LinearEquiv.ofBijective (tensorContraction t) ht).apply_symm_apply _

/-- Invert a perfect tensor contraction and pull its second module back along
an equivalence with the first module. -/
def inverseTensorPairing : M ≃ₗ[R] Module.Dual R M :=
  L.symm.trans (inverseTensorDuality t ht)

@[simp]
lemma tensorContraction_inverseTensorPairing (x : M) :
    tensorContraction t (inverseTensorPairing t ht L x) = L.symm x :=
  tensorContraction_inverseTensorDuality t ht (L.symm x)

private lemma tensorContraction_transported (x : M) :
    tensorContraction (TensorProduct.map LinearMap.id L.toLinearMap t)
      (inverseTensorPairing t ht L x) = x := by
  rw [tensorContraction_map, LinearMap.dualMap_id, LinearMap.id_apply,
    tensorContraction_inverseTensorPairing, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

/-- If the tensor transported to the tensor square is negated by interchanging
its two factors, its inverse pairing is skew. -/
lemma inverseTensorPairing_skew
    (h : TensorProduct.comm R M M (TensorProduct.map LinearMap.id L.toLinearMap t) =
      -(TensorProduct.map LinearMap.id L.toLinearMap t)) (x y : M) :
    inverseTensorPairing t ht L x y = -inverseTensorPairing t ht L y x := by
  have hxy := tensorContraction_flip (TensorProduct.map LinearMap.id L.toLinearMap t)
    (inverseTensorPairing t ht L y) (inverseTensorPairing t ht L x)
  rw [h, map_neg, LinearMap.neg_apply, map_neg, tensorContraction_transported,
    tensorContraction_transported] at hxy
  exact hxy.symm

/-- Tensor functoriality and the commutative square with the transport map
turn into adjunction for the inverse pairing. -/
lemma inverseTensorPairing_adjoint (a b : Module.End R M) (d : Module.End R N)
    (h : TensorProduct.map b LinearMap.id t = TensorProduct.map LinearMap.id d t)
    (hL : a.comp L.toLinearMap = L.toLinearMap.comp d) (x y : M) :
    inverseTensorPairing t ht L (a x) y = inverseTensorPairing t ht L x (b y) := by
  have htensor (φ : Module.Dual R M) :
      tensorContraction t (b.dualMap φ) = d (tensorContraction t φ) := by
    have he := DFunLike.congr_fun (congrArg tensorContraction h) φ
    simpa only [tensorContraction_map, LinearMap.id_apply, LinearMap.dualMap_id] using he
  suffices hdual : inverseTensorPairing t ht L (a x) = b.dualMap (inverseTensorPairing t ht L x) from
    DFunLike.congr_fun hdual y
  apply ht.1
  rw [tensorContraction_inverseTensorPairing, htensor, tensorContraction_inverseTensorPairing]
  apply L.injective
  rw [LinearEquiv.apply_symm_apply]
  have hp := DFunLike.congr_fun hL (L.symm x)
  change a (L (L.symm x)) = L (d (L.symm x)) at hp
  rwa [LinearEquiv.apply_symm_apply] at hp

/-- Transporting both tensor factors by equivalences transports inverse
contraction with their usual dual variance. -/
lemma inverseTensorDuality_natural (f : M ≃ₗ[R] M') (g : N ≃ₗ[R] N') (t' : M' ⊗[R] N')
    (ht' : Function.Bijective (tensorContraction t')) (h : TensorProduct.map f.toLinearMap g.toLinearMap t = t')
    (x : M) (z : N) : inverseTensorDuality t' ht' (g z) (f x) = inverseTensorDuality t ht z x := by
  suffices hdual : f.toLinearMap.dualMap (inverseTensorDuality t' ht' (g z)) = inverseTensorDuality t ht z from
    DFunLike.congr_fun hdual x
  apply ht.1
  apply g.injective
  rw [tensorContraction_inverseTensorDuality]
  have he := tensorContraction_map f.toLinearMap g.toLinearMap t (inverseTensorDuality t' ht' (g z))
  rw [h, tensorContraction_inverseTensorDuality] at he
  exact he.symm

end Langlands.Algebra
