import Langlands.Algebra.InducedAlgebraModule
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-! # Coordinates on induction along a right module factorization -/

open scoped TensorProduct

namespace Langlands.Algebra.InducedAlgebraModule

noncomputable section

variable {C A B E V : Type*} [CommRing C] [Ring A] [Ring B] [Algebra C A] [Algebra C B]
  [AddCommGroup E] [Module C E] [AddCommGroup V] [Module C V]
  (i : B →ₐ[C] A) (d : B →ₐ[C] Module.End C E) (p : V ⊗[C] B ≃ₗ[C] A)

private def evaluate : A ⊗[C] E →ₗ[C] V ⊗[C] E :=
  TensorProduct.map LinearMap.id (TensorProduct.lift d.toLinearMap) ∘ₗ
    (TensorProduct.assoc C V B E).toLinearMap ∘ₗ p.symm.toLinearMap.rTensor E

private theorem evaluate_tmul (v : V) (b : B) (e : E) :
    evaluate d p (p (v ⊗ₜ[C] b) ⊗ₜ[C] e) = v ⊗ₜ[C] (d b e) := by
  simp [evaluate]

variable
  (hp : ∀ (v : V) (b c : B), p (v ⊗ₜ[C] (b * c)) = p (v ⊗ₜ[C] b) * i c)

include hp in
private theorem evaluate_balance (a : A) (b : B) (e : E) :
    evaluate d p ((a * i b) ⊗ₜ[C] e) = evaluate d p (a ⊗ₜ[C] (d b e)) := by
  obtain ⟨z, rfl⟩ := p.surjective a
  induction z using TensorProduct.inductionOn with
  | tmul v c =>
    rw [← hp, evaluate_tmul, evaluate_tmul, map_mul, Module.End.mul_apply]
  | add z z' hz hz' =>
    simpa only [map_add, add_mul, TensorProduct.add_tmul] using congrArg₂ (· + ·) hz hz'

private def coordinatesMap : Space i d →ₗ[C] V ⊗[C] E :=
  (relations i d).liftQ (evaluate d p) (by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, b, e, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub, evaluate_balance i d p hp, sub_self])

private theorem coordinatesMap_tensor (v : V) (b : B) (e : E) :
    coordinatesMap i d p hp (tensor i d (p (v ⊗ₜ[C] b)) e) = v ⊗ₜ[C] (d b e) :=
  evaluate_tmul d p v b e

private def insert : V ⊗[C] E →ₗ[C] Space i d :=
  (relations i d).mkQ ∘ₗ
    (p.toLinearMap ∘ₗ (TensorProduct.mk C V B).flip 1).rTensor E

private theorem insert_tmul (v : V) (e : E) :
    insert i d p (v ⊗ₜ[C] e) = tensor i d (p (v ⊗ₜ[C] (1 : B))) e := by
  rw [insert, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.comp_apply,
    LinearMap.flip_apply, TensorProduct.mk_apply, tensor]
  rfl

/-- A factorization of `A` as a free right `B`-module gives coordinates on `A ⊗[B] E`. -/
def coordinates : Space i d ≃ₗ[C] V ⊗[C] E :=
  LinearEquiv.ofLinearMap (coordinatesMap i d p hp) (insert i d p)
    (TensorProduct.ext' fun v e => by
      rw [LinearMap.comp_apply, insert_tmul, coordinatesMap_tensor, map_one,
        Module.End.one_apply, LinearMap.id_apply])
    (hom_ext i d fun a e => by
      obtain ⟨z, rfl⟩ := p.surjective a
      change (insert i d p ∘ₗ coordinatesMap i d p hp ∘ₗ
        (relations i d).mkQ ∘ₗ (TensorProduct.mk C A E).flip e ∘ₗ p.toLinearMap) z =
        ((relations i d).mkQ ∘ₗ (TensorProduct.mk C A E).flip e ∘ₗ p.toLinearMap) z
      apply DFunLike.congr_fun
      apply TensorProduct.ext'
      intro v b
      change insert i d p (coordinatesMap i d p hp (tensor i d (p (v ⊗ₜ[C] b)) e)) =
        tensor i d (p (v ⊗ₜ[C] b)) e
      rw [coordinatesMap_tensor, insert_tmul, ← balance i d, ← hp, one_mul])

@[simp]
theorem coordinates_tensor (v : V) (b : B) (e : E) :
    coordinates i d p hp (tensor i d (p (v ⊗ₜ[C] b)) e) = v ⊗ₜ[C] (d b e) :=
  coordinatesMap_tensor i d p hp v b e

@[simp]
theorem coordinates_symm_tmul (v : V) (e : E) :
    (coordinates i d p hp).symm (v ⊗ₜ[C] e) = tensor i d (p (v ⊗ₜ[C] (1 : B))) e :=
  insert_tmul i d p v e

end

end Langlands.Algebra.InducedAlgebraModule
