import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Charpoly.BaseChange

/-! # Fixed points on the complex torus of an integral lattice -/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open Multiplicative

universe u

/-- Fixed complex points, with `θ` acting on characters by pullback. -/
def torusFixed {X : Type*} [AddCommGroup X] (θ : X ≃ₗ[ℤ] X) :
    Subgroup (Multiplicative X →* ℂˣ) where
  carrier := {t | ∀ x, t (ofAdd (θ x)) = t (ofAdd x)}
  one_mem' _ := rfl
  mul_mem' h k x := by simp only [MonoidHom.mul_apply, h x, k x]
  inv_mem' h x := by simp only [MonoidHom.inv_apply, h x]

/-- Rational injectivity criterion and order of the fixed group. -/
def TorusFixedPointsStatement : Prop :=
  ∀ {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (θ : X ≃ₗ[ℤ] X),
    let d := θ.toLinearMap - 1
    (Function.Injective (d.baseChange ℚ) ↔ LinearMap.det d ≠ 0) ∧
    (LinearMap.det d ≠ 0 → Finite (torusFixed θ) ∧
      Nat.card (torusFixed θ) = (LinearMap.det d).natAbs)

end Langlands.Stabilization.Coefficient
