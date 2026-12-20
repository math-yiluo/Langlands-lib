import Langlands.Endoscopy.LocalDuality.Components
import Langlands.Stabilization.Coefficient.TorusFixed
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # The fixed central torus and its map to the quotient torus -/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open Endoscopy.LocalDuality Representation Multiplicative

universe u

variable {X : Type u} [AddCommGroup X] (θ : X ≃ₗ[ℤ] X)

/-- Cyclic action on the character lattice of the connected Galois-fixed centre. -/
def twistPowers : Representation ℤ (Multiplicative ℤ) X where
  toFun n := (θ ^ n.toAdd).toLinearMap
  map_one' := by change (θ ^ (0 : ℤ)).toLinearMap = 1; rw [zpow_zero]; rfl
  map_mul' m n := by
    change (θ ^ (m.toAdd + n.toAdd)).toLinearMap = _
    rw [zpow_add]
    rfl

theorem twistPowers_one : twistPowers θ (ofAdd (1 : ℤ)) = θ.toLinearMap := by
  change (θ ^ (1 : ℤ)).toLinearMap = _
  rw [zpow_one]

/-- Fixed complex points with the evaluation topology. -/
abbrev Kappa := fixedDual (twistPowers θ)

/-- Character lattice of the quotient by the connected fixed torus. -/
def movingLattice : Submodule ℤ X :=
  (Submodule.torsion ℤ (Coinvariants (twistPowers θ))).comap (Coinvariants.mk (twistPowers θ))

theorem movingLattice_map : (movingLattice θ).map θ.toLinearMap = movingLattice θ := by
  have h (x : X) : θ x ∈ movingLattice θ ↔ x ∈ movingLattice θ := by
    have e := Coinvariants.mk_self_apply (twistPowers θ) (ofAdd (1 : ℤ)) x
    rw [twistPowers_one] at e
    exact iff_of_eq (congrArg (· ∈ Submodule.torsion ℤ _) e)
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact (h x).mpr hx
  · intro x hx
    obtain ⟨y, rfl⟩ := θ.surjective x
    exact ⟨y, (h y).mp hx, rfl⟩

/-- Pullback by the induced automorphism on the quotient torus. -/
def movingTwist : movingLattice θ ≃ₗ[ℤ] movingLattice θ :=
  θ.ofSubmodules _ _ (movingLattice_map θ)

/-- The map on fixed points induced by the quotient of tori. -/
def kappaRestriction : Kappa θ →* torusFixed (movingTwist θ) where
  toFun t := ⟨t.val.comp (movingLattice θ).subtype.toAddMonoidHom.toMultiplicative, by
    intro x
    have h := t.property (ofAdd (1 : ℤ)) x.val
    rw [twistPowers_one] at h
    exact h⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Absolute real determinant on the moving part of the character space. -/
def movingDet : ℝ := |LinearMap.det ((movingTwist θ).toLinearMap - 1 |>.baseChange ℝ)|

/-- Identification of the component group and the precise index in the determinant formula. -/
def KappaStatement : Prop :=
  ∀ {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (θ : X ≃ₗ[ℤ] X),
    let d := θ.toLinearMap - 1
    (∀ x, d (d x) = 0 → d x = 0) →
    (∀ x, x ∈ movingLattice θ ↔ ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ LinearMap.range d) ∧
    Finite (torusFixed (movingTwist θ)) ∧ Finite (Components (twistPowers θ)) ∧
    (∃ e : Components (twistPowers θ) ≃* (kappaRestriction θ).range,
      ∀ t : Kappa θ, (e (component (twistPowers θ) t)).val = kappaRestriction θ t) ∧
    (Nat.card (Components (twistPowers θ)) : ℝ) * (kappaRestriction θ).range.index = movingDet θ ∧
    (LinearMap.ker d ⊔ movingLattice θ = ⊤ → Function.Surjective (kappaRestriction θ))

end Langlands.Stabilization.Coefficient
