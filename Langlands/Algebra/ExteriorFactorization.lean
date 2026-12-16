import Mathlib.LinearAlgebra.ExteriorAlgebra.Product
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Exterior algebra factorization along a stable splitting -/

namespace Langlands.Algebra

open scoped TensorProduct

universe u v w

/-- Ordered multiplication along a splitting identifies exterior algebras as
graded left modules, naturally for every endomorphism preserving the splitting. -/
def ExteriorFactorizationStatement : Prop :=
  ∀ (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V]
    (W : Type w) [AddCommGroup W] [Module F W] (i : V →ₗ[F] W) (U : Submodule F W),
    Function.Injective i → IsCompl i.range U →
    ∃ e : (ExteriorAlgebra F V ⊗[F] ExteriorAlgebra F U) ≃ₗ[F] ExteriorAlgebra F W,
      (∀ a b, e (a ⊗ₜ[F] b) = ExteriorAlgebra.map i a * ExteriorAlgebra.map U.subtype b) ∧
      (∀ (a : ExteriorAlgebra F V) t, e (a • t) = ExteriorAlgebra.map i a * e t) ∧
      (∀ n : ℕ,
        (Submodule.span F {t | ∃ (p q : ℕ) (a : ⋀[F]^p V) (b : ⋀[F]^q U),
          p + q = n ∧ t = a.val ⊗ₜ[F] b.val}).map e.toLinearMap = ⋀[F]^n W) ∧
      ∀ (σ : V →ₗ[F] V) (τ : W →ₗ[F] W), (∀ x, τ (i x) = i (σ x)) →
        ∀ (h : ∀ x ∈ U, τ x ∈ U) t,
          e (TensorProduct.map (ExteriorAlgebra.map σ).toLinearMap
            (ExteriorAlgebra.map (τ.restrict h)).toLinearMap t) = ExteriorAlgebra.map τ (e t)

end Langlands.Algebra
