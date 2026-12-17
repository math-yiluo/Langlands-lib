import Langlands.Representation.InvariantQuotient
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-! # Descent of invariant tensors along a finite deck torsor -/

noncomputable section

open scoped TensorProduct
open SemidirectProduct

namespace Langlands.Representation

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]
  {W Θ : Type*} [Group W] [Group Θ] [Finite Θ] {φ : Θ →* MulAut W}
  {V D : Type*} [AddCommGroup V] [Module K V] [AddCommGroup D] [Module K D]
  {I : Type*} [Finite I] {Q : I → Type*} [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)]
  (τ : W ⋊[φ] Θ →* (V ≃ₗ[K] V)) (e : D ≃ₗ[K] ∀ i, Θ → Q i)

namespace DeckInvariants

/-- Change trivializations in the Lie factor while evaluating the sections factor
in each deck coordinate. The order of the tensor factors is reversed locally. -/
def coordinates : V ⊗[K] D ≃ₗ[K] ∀ i, Θ → Q i ⊗[K] V := by
  classical
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite Θ
  exact TensorProduct.congr (LinearEquiv.refl K V) e ≪≫ₗ
    TensorProduct.piRight K K V (fun i => Θ → Q i) ≪≫ₗ
    LinearEquiv.piCongrRight fun i =>
      TensorProduct.piRight K K V (fun _ : Θ => Q i) ≪≫ₗ
      LinearEquiv.piCongrRight fun θ =>
        TensorProduct.comm K V (Q i) ≪≫ₗ
        TensorProduct.congr (LinearEquiv.refl K (Q i)) (τ (inr θ))

@[simp] theorem coordinates_tmul (v : V) (d : D) (i : I) (θ : Θ) :
    coordinates τ e (v ⊗ₜ[K] d) i θ = e d i θ ⊗ₜ[K] τ (inr θ) v := rfl

variable [∀ i, Module R (Q i)] [∀ i, IsScalarTower K R (Q i)]
  (F : W ⋊[φ] Θ → D →ₗ[K] D) (A : ∀ i, _root_.Representation R W (Q i))
  (δ : _root_.Representation K W V)
  (hδ : ∀ w v, τ (inl w) v = δ w v)
  (he : ∀ (g : W ⋊[φ] Θ) d i θ,
    e (F g d) i θ = A i (φ θ g.left) (e d i (θ * g.right)))

include hδ he in
theorem coordinates_action (g : W ⋊[φ] Θ) (x : V ⊗[K] D) (i : I) (θ : Θ) :
    coordinates τ e (TensorProduct.map (τ g).toLinearMap (F g) x) i θ =
      diagonal (A i) δ (φ θ g.left) (coordinates τ e x i (θ * g.right)) := by
  induction x using TensorProduct.inductionOn with
  | tmul v d =>
    rw [TensorProduct.map_tmul, coordinates_tmul, coordinates_tmul, he]
    change _ ⊗ₜ[K] τ (inr θ) (τ g v) =
      A i (φ θ g.left) _ ⊗ₜ[K] δ (φ θ g.left) (τ (inr (θ * g.right)) v)
    have h : (inr θ : W ⋊[φ] Θ) * g = inl (φ θ g.left) * inr (θ * g.right) := by
      ext <;> simp
    rw [← hδ, ← LinearEquiv.mul_apply, ← map_mul, h, map_mul, LinearEquiv.mul_apply]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

end DeckInvariants

open DeckInvariants

variable [∀ i, Module R (Q i)] [∀ i, IsScalarTower K R (Q i)]
  (F : W ⋊[φ] Θ → D →ₗ[K] D) (A : ∀ i, _root_.Representation R W (Q i))
  (δ : _root_.Representation K W V)

/-- Descent by evaluation at the identity deck coordinate. Suppose that `e` decomposes
sections by orbit `i` and inverse deck coordinate `θ`. The action of `g` on a section
in this description reads the `θ * g.right` coordinate and acts there by `φ θ g.left`.
A tensor fixed by the full semidirect product gives one tensor fixed by `W` per orbit.
No averaging over the deck group is involved. -/
def deckInvariantsEquiv
    (hδ : ∀ w v, τ (inl w) v = δ w v)
    (he : ∀ (g : W ⋊[φ] Θ) d i θ,
      e (F g d) i θ = A i (φ θ g.left) (e d i (θ * g.right))) :
    ↥(⨅ g : W ⋊[φ] Θ, LinearMap.ker
      (TensorProduct.map (τ g).toLinearMap (F g) - LinearMap.id)) ≃ₗ[K]
        ∀ i, (diagonal (A i) δ).invariants := by
  let E := coordinates τ e
  let S := ⨅ g : W ⋊[φ] Θ, LinearMap.ker
    (TensorProduct.map (τ g).toLinearMap (F g) - LinearMap.id)
  have cond (x : S) (g : W ⋊[φ] Θ) (i : I) (θ : Θ) :
      E x.val i θ = diagonal (A i) δ (φ θ g.left) (E x.val i (θ * g.right)) := by
    have h : TensorProduct.map (τ g).toLinearMap (F g) x.val = x.val :=
      sub_eq_zero.mp ((Submodule.mem_iInf _).mp x.property g)
    simpa only [h] using coordinates_action τ e F A δ hδ he g x.val i θ
  refine {
    toFun := fun x i => ⟨E x.val i 1, fun w => ?_⟩
    invFun := fun y => ⟨E.symm (fun i _ => (y i).val), ?_⟩
    left_inv := fun x => ?_
    right_inv := fun y => ?_
    map_add' := fun x y => ?_
    map_smul' := fun c x => ?_ }
  · simpa using (cond x (inl w) i 1).symm
  · funext i
    apply Subtype.ext
    simp
  · funext i
    apply Subtype.ext
    simp
  · apply (Submodule.mem_iInf _).mpr
    intro g
    apply LinearMap.mem_ker.mpr
    apply sub_eq_zero.mpr
    apply E.injective
    funext i θ
    rw [LinearMap.id_apply, coordinates_action τ e F A δ hδ he, E.apply_symm_apply]
    exact (y i).property _
  · apply Subtype.ext
    apply E.injective
    rw [E.apply_symm_apply]
    funext i θ
    simpa using cond x (inr θ) i 1
  · funext i
    apply Subtype.ext
    simp

end Langlands.Representation
