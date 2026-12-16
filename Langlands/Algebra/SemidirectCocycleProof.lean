import Langlands.Algebra.SemidirectCocycle

/-! # Coordinates and uniqueness of transfer by a cocycle -/

namespace Langlands.SemidirectCocycle

open SemidirectProduct

/-- The ambient image and the quotient determine transfer, and transfer is injective
exactly when its restriction to the normal factor is injective. -/
theorem transfer_spec : TransferStatement := by
  intro W Ω Γ U _ _ _ _ φ θ ψ i h f
  have hleft (x : U ⋊[ψ] Γ) : (f x).left = i x.left * (θ x.right).left := rfl
  have hinl (u : U) : f (inl u) = inl (i u) := by
    apply SemidirectProduct.ext
    · simp [hleft]
    · rfl
  have hamb (x : U ⋊[ψ] Γ) : ambient θ (f x) = inl (i x.left) * θ x.right := by
    apply SemidirectProduct.ext
    · change (f x).left = _
      simp [hleft]
    · change (θ x.right).right = _
      simp
  refine ⟨hinl, fun _ => rfl, hleft, ?_, ?_⟩
  · intro g
    constructor
    · intro hg
      rw [hg]
      exact ⟨fun _ => rfl, hamb⟩
    · rintro ⟨hr, ha⟩
      apply MonoidHom.ext
      intro x
      have hl := congrArg SemidirectProduct.left ((ha x).trans (hamb x).symm)
      exact SemidirectProduct.ext hl (hr x)
  · constructor
    · intro hf u v huv
      apply inl_injective (φ := ψ)
      apply hf
      rw [hinl, hinl, huv]
    · intro hi x y hxy
      have hr := congrArg SemidirectProduct.right hxy
      change x.right = y.right at hr
      have hl := congrArg SemidirectProduct.left hxy
      rw [hleft, hleft, hr] at hl
      exact SemidirectProduct.ext (hi (mul_right_cancel hl)) hr

end Langlands.SemidirectCocycle
