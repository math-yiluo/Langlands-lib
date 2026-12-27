import Langlands.Endoscopy.LocalDuality.Components
import Mathlib.Topology.Algebra.Group.Quotient

/-! # The component label of a fixed dual torus modulo a fixed centre -/

noncomputable section

open Langlands.Endoscopy.LocalDuality Multiplicative

namespace Langlands.Stabilization.Ordinary.Local

universe u v

namespace FibreLabel

variable {Γ : Type u} [Group Γ] {X : Type v} [AddCommGroup X]
  (ρ : Representation ℤ Γ X) (Y : Submodule ℤ X)

/-- The fixed subgroup of the annihilator of the coroot lattice. -/
def centre : Subgroup (fixedDual ρ) where
  carrier := {κ | ∀ y ∈ Y, κ.val (ofAdd y) = 1}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {κ η} h k y hy => by
    simp only [Subgroup.coe_mul, MonoidHom.mul_apply, h y hy, k y hy, mul_one]
  inv_mem' := fun {κ} h y hy => by
    simp only [Subgroup.coe_inv, MonoidHom.inv_apply, h y hy, inv_one]

/-- Fixed dual torus divided by fixed centre, in this order. -/
abbrev Relative := (fixedDual ρ) ⧸ centre ρ Y

/-- The group of components of the relative fixed points. -/
abbrev Kappa := (Relative ρ Y) ⧸ Subgroup.connectedComponentOfOne (Relative ρ Y)

/-- The label represented by a fixed character. -/
def label : fixedDual ρ →* Kappa ρ Y :=
  (QuotientGroup.mk' _).comp (QuotientGroup.mk' (centre ρ Y))

end FibreLabel

open FibreLabel

/-- A label is trivial precisely when it is trivial on the coroot
lattice elements killed by the group norm. -/
def FibreLabelStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [Fintype Γ] (X : Type v) [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : Representation ℤ Γ X)
    (Y : Submodule ℤ X) (κ : fixedDual ρ),
    label ρ Y κ = 1 ↔ ∀ y ∈ Y, ρ.norm y = 0 → κ.val (ofAdd y) = 1

end Langlands.Stabilization.Ordinary.Local
