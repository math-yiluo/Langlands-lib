import Mathlib.GroupTheory.SemidirectProduct

/-! # Change of action by a nonabelian cocycle -/

namespace Langlands.SemidirectCocycle

open SemidirectProduct

variable {W Ω Γ U : Type*} [Group W] [Group Ω] [Group Γ] [Group U]
  {φ : Ω →* MulAut W} (θ : Γ →* W ⋊[φ] Ω)

/-- The action through the projection to the acting group. -/
def projected : Γ →* MulAut W := φ.comp (rightHom.comp θ)

/-- The action on the normal factor by conjugation through the full lift. -/
def twisted : Γ →* MulAut W where
  toFun a := MulAut.conj (θ a).left * projected θ a
  map_one' := by simp [projected]
  map_mul' a b := by
    ext x
    simp [MulAut.conj_apply, projected, mul_assoc]

/-- The first coordinate of the lift is a crossed homomorphism. -/
theorem cocycle (a b : Γ) :
    (θ (a * b)).left = (θ a).left * projected θ a (θ b).left := by
  rw [map_mul]
  rfl

/-- Change coordinates from the action by conjugation to the projected action. -/
def untwist : W ⋊[twisted θ] Γ ≃* W ⋊[projected θ] Γ where
  toFun x := ⟨x.left * (θ x.right).left, x.right⟩
  invFun x := ⟨x.left * (θ x.right).left⁻¹, x.right⟩
  left_inv x := by apply SemidirectProduct.ext <;> simp
  right_inv x := by apply SemidirectProduct.ext <;> simp
  map_mul' x y := by
    apply SemidirectProduct.ext
    · simp only [mul_left, mul_right, cocycle]
      rw [map_mul (projected θ x.right)]
      change x.left * ((θ x.right).left * projected θ x.right y.left *
        (θ x.right).left⁻¹) * _ = _
      simp only [mul_assoc, inv_mul_cancel_left]
    · rfl

/-- Retain the image in the ambient semidirect product. -/
def ambient : W ⋊[projected θ] Γ →* W ⋊[φ] Ω :=
  SemidirectProduct.map (MonoidHom.id _) (rightHom.comp θ) (fun _ => rfl)

variable {ψ : Γ →* MulAut U} (i : U →* W)

/-- A homomorphism equivariant for the action by conjugation gives a homomorphism
into the product for the projected action. -/
def transfer (h : ∀ a u, i (ψ a u) = twisted θ a (i u)) :
    U ⋊[ψ] Γ →* W ⋊[projected θ] Γ :=
  (untwist θ).toMonoidHom.comp (SemidirectProduct.map i (MonoidHom.id _)
    (fun a => MonoidHom.ext (h a)))

/-- The transfer is characterized by its projection to the common quotient and
its image in the ambient semidirect product. It is injective exactly when `i` is. -/
def TransferStatement : Prop :=
  ∀ (W Ω Γ U : Type*) [Group W] [Group Ω] [Group Γ] [Group U]
    (φ : Ω →* MulAut W) (θ : Γ →* W ⋊[φ] Ω) (ψ : Γ →* MulAut U) (i : U →* W)
    (h : ∀ a u, i (ψ a u) = twisted θ a (i u)),
    let f := transfer θ i h
    (∀ u, f (inl u) = inl (i u)) ∧
    (∀ x, (f x).right = x.right) ∧
    (∀ x, (f x).left = i x.left * (θ x.right).left) ∧
    (∀ g : U ⋊[ψ] Γ →* W ⋊[projected θ] Γ, g = f ↔
      (∀ x, (g x).right = x.right) ∧
      ∀ x, ambient θ (g x) = inl (i x.left) * θ x.right) ∧
    (Function.Injective f ↔ Function.Injective i)

end Langlands.SemidirectCocycle
