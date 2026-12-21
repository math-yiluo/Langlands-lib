import Langlands.Stabilization.Coefficient.Global
import Langlands.Stabilization.Coefficient.TorusFixed
import Mathlib.Algebra.BigOperators.Finprod

/-! # Fixed and conjugacy parameters in twisted descent -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient Multiplicative

variable {X : Type*} [AddCommGroup X] (θ : X ≃ₗ[ℤ] X)

/-- The map `1 - θ` on complex points, by pullback along `1 - θ` on characters. -/
def torusDifference : (Multiplicative X →* ℂˣ) →* (Multiplicative X →* ℂˣ) where
  toFun t := t.comp (1 - θ.toLinearMap).toAddMonoidHom.toMultiplicative
  map_one' := rfl
  map_mul' _ _ := rfl

instance torusDifference_normal : (torusDifference θ).range.Normal where
  conj_mem t ht g := by
    rw [mul_comm g t, mul_inv_cancel_right t g]
    exact ht

/-- The natural map from twist-fixed points to twisted conjugacy classes. -/
def torusParameter : torusFixed θ →* (Multiplicative X →* ℂˣ) ⧸ (torusDifference θ).range :=
  (QuotientGroup.mk' (torusDifference θ).range).comp (torusFixed θ).subtype

/-- MW I.3.3 (2) in relative torus coordinates, with the finite sum change of
variables used in VI.6.5. -/
def TorusParameterStatement : Prop :=
  ∀ {X : Type*} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (θ : X ≃ₗ[ℤ] X),
    let d := 1 - θ.toLinearMap
    (∀ x, d (d x) = 0 → d x = 0) →
    let p := torusParameter θ
    Function.Surjective p ∧ Finite p.ker ∧ (Nat.card p.ker : ℚ) = quotientDet ℚ θ ∧
      ∀ S : Set ((Multiplicative X →* ℂˣ) ⧸ (torusDifference θ).range), S.Finite →
        (p ⁻¹' S).Finite ∧ ∀ f : S → ℂ,
          ∑ᶠ x : ↥(p ⁻¹' S), f ⟨p x.val, x.property⟩ =
            (quotientDet ℚ θ : ℂ) * ∑ᶠ y : S, f y

end Langlands.Stabilization.Descent
