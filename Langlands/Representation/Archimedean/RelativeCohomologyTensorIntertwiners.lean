import Langlands.Representation.Archimedean.RelativeCohomologyTangent
import Mathlib.LinearAlgebra.Contraction

/-! # Relative cochains with finite-dimensional tensor coefficients -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Representation

variable {K X V W : Type*} [Group K] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (α : Representation ℂ K X) (ρ : Representation ℂ K V) (τ : Representation ℂ K W)

/-- Moving a finite-dimensional tensor factor in the target to a dual factor in the source
gives an equivalence of spaces of intertwiners. -/
def intertwiningMapTensorRightEquiv :
    α.IntertwiningMap (ρ.tprod τ) ≃ₗ[ℂ] (α.tprod τ.dual).IntertwiningMap ρ := by
  let H : V ⊗[ℂ] W ≃ₗ[ℂ] (Module.Dual ℂ W →ₗ[ℂ] V) :=
    _root_.TensorProduct.comm ℂ V W ≪≫ₗ
      TensorProduct.congr (Module.evalEquiv ℂ W) (LinearEquiv.refl ℂ V) ≪≫ₗ
      dualTensorHomEquiv ℂ (Module.Dual ℂ W) V
  have H_tmul (v : V) (w : W) (l : Module.Dual ℂ W) :
      H (v ⊗ₜ[ℂ] w) l = l w • v := by
    simp [H]
  have H_action (k : K) (z : V ⊗[ℂ] W) (l : Module.Dual ℂ W) :
      H ((ρ.tprod τ) k z) (τ.dual k l) = ρ k (H z l) := by
    induction z using TensorProduct.inductionOn with
    | tmul v w =>
      have hinv : τ k⁻¹ (τ k w) = w := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
      simp only [Representation.tprod_apply, TensorProduct.map_tmul, H_tmul, map_smul,
        Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply, hinv]
    | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz']
  let E : (X →ₗ[ℂ] V ⊗[ℂ] W) ≃ₗ[ℂ] (X ⊗[ℂ] Module.Dual ℂ W →ₗ[ℂ] V) :=
    LinearEquiv.congrRight H ≪≫ₗ TensorProduct.lift.equiv (RingHom.id ℂ) X (Module.Dual ℂ W) V
  have E_tmul (f : X →ₗ[ℂ] V ⊗[ℂ] W) (x : X) (l : Module.Dual ℂ W) :
      E f (x ⊗ₜ[ℂ] l) = H (f x) l := rfl
  have intertwines (f : X →ₗ[ℂ] V ⊗[ℂ] W) :
      (∀ k, f ∘ₗ α k = (ρ.tprod τ) k ∘ₗ f) ↔
        ∀ k, E f ∘ₗ (α.tprod τ.dual) k = ρ k ∘ₗ E f := by
    constructor
    · intro hf k
      apply TensorProduct.ext'
      intro x l
      change E f (α k x ⊗ₜ[ℂ] τ.dual k l) = ρ k (E f (x ⊗ₜ[ℂ] l))
      simp only [E_tmul]
      have h := LinearMap.congr_fun (hf k) x
      change f (α k x) = (ρ.tprod τ) k (f x) at h
      rw [h, H_action]
    · intro hf k
      ext x
      apply H.injective
      ext l
      let l' := τ.dual k⁻¹ l
      have hl' : τ.dual k l' = l := by
        change τ.dual k (τ.dual k⁻¹ l) = l
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      have h := LinearMap.congr_fun (hf k) (x ⊗ₜ[ℂ] l')
      change E f (α k x ⊗ₜ[ℂ] τ.dual k l') = ρ k (E f (x ⊗ₜ[ℂ] l')) at h
      simp only [E_tmul, ← H_action, hl'] at h
      exact h
  let J : α.IntertwiningMap (ρ.tprod τ) →ₗ[ℂ] (α.tprod τ.dual).IntertwiningMap ρ :=
    { toFun := fun f => ⟨E f.toLinearMap, (intertwines f.toLinearMap).mp f.isIntertwining'⟩
      map_add' := fun f g => IntertwiningMap.ext (map_add E f.toLinearMap g.toLinearMap)
      map_smul' := fun c f => IntertwiningMap.ext (map_smul E c f.toLinearMap) }
  refine LinearEquiv.ofBijective J ⟨?_, ?_⟩
  · intro f g h
    exact IntertwiningMap.ext (E.injective (congrArg IntertwiningMap.toLinearMap h))
  · intro g
    let f := E.symm g.toLinearMap
    have h : E f = g.toLinearMap := E.apply_symm_apply _
    have hf := (intertwines f).mpr (by rw [h]; exact g.isIntertwining')
    exact ⟨⟨f, hf⟩, IntertwiningMap.ext h⟩

end Representation

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  (P : HarishChandraPair K L) (ρ : Representation ℂ K V) (τ : Representation ℂ K W)
  (π : L →ₗ⁅ℂ⁆ Module.End ℂ (V ⊗[ℂ] W))

/-- The compact intertwiners computing the relative cochains with tensor coefficients, with
the contragredient of the finite-dimensional factor on the source. -/
def tensorCochainsEquivTangentIntertwiners (hP : P.IsCompatible)
    (hρτ : ∀ γ Y, P.IsTangent γ Y → ∀ (v : V ⊗[ℂ] W) (ℓ : Module.Dual ℂ (V ⊗[ℂ] W)),
      HasDerivAt (fun t => ℓ ((ρ.tprod τ) (γ t) v)) (ℓ (π Y v)) 0)
    (q : ℕ) :
    P.cochains (ρ.tprod τ) π q ≃ₗ[ℂ] ((P.tangentExteriorAction q).tprod τ.dual).IntertwiningMap ρ :=
  P.cochainsEquivTangentIntertwiners hP hρτ q ≪≫ₗ
    Representation.intertwiningMapTensorRightEquiv (P.tangentExteriorAction q) ρ τ

end Langlands.Archimedean.HarishChandraPair
