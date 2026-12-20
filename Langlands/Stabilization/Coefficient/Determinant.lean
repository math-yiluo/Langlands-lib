import Langlands.Stabilization.Coefficient.Global
import Langlands.Stabilization.Coefficient.Kappa
import Mathlib.LinearAlgebra.Prod

/-! # Quotient determinants and the two-factor exchange -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.LocalDuality

universe u

/-- Passage from the moving sublattice to the quotient by the fixed subspace. -/
def QuotientDeterminantStatement : Prop :=
  ∀ {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (θ : X ≃ₗ[ℤ] X),
    let d := θ.toLinearMap - 1
    (∀ x, d (d x) = 0 → d x = 0) →
    Function.Bijective (((d.baseChange ℝ).ker.mkQ).comp
      ((movingLattice θ).subtype.baseChange ℝ)) ∧
    (quotientDet ℚ θ : ℝ) = quotientDet ℝ θ ∧
    quotientDet ℝ θ = movingDet θ ∧ 0 < quotientDet ℚ θ

/-- Swapping the two factors of a split rank-two torus has a nontrivial lifting index. -/
def ExchangeStatement : Prop :=
  let θ := LinearEquiv.prodComm ℤ ℤ ℤ
  Nat.card (Components (twistPowers θ)) = 1 ∧
    Nat.card (torusFixed (movingTwist θ)) = 2 ∧
    (kappaRestriction θ).range.index = 2 ∧
    quotientDet ℚ θ = 2 ∧ quotientDet ℝ θ = 2

/-- Comparison on the real quotient and an example in which the component count is smaller. -/
def DeterminantStatement : Prop :=
  QuotientDeterminantStatement.{u} ∧ ExchangeStatement

end Langlands.Stabilization.Coefficient
