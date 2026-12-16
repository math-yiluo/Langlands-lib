import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.Units

/-! # Complex points of a fixed diagonalizable group and their components -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open Representation Multiplicative

universe u v

variable {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M] (ρ : Representation ℤ Γ M)

/-- Fixed complex points of the diagonalizable group with character module `M`. -/
def fixedDual : Subgroup (Multiplicative M →* ℂˣ) where
  carrier := {κ | ∀ (σ : Γ) (x : M), κ (ofAdd (ρ σ x)) = κ (ofAdd x)}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {κ η} h k σ x => by simp only [MonoidHom.mul_apply, h σ x, k σ x]
  inv_mem' := fun {κ} h σ x => by simp only [MonoidHom.inv_apply, h σ x]

/-- All evaluation coordinates of a fixed point. -/
def coordinates : fixedDual ρ →* (M → ℂˣ) where
  toFun κ x := κ.val (ofAdd x)
  map_one' := rfl
  map_mul' _ _ := rfl

instance : TopologicalSpace (fixedDual ρ) := TopologicalSpace.induced (coordinates ρ) inferInstance

instance : IsTopologicalGroup (fixedDual ρ) := isTopologicalGroup_induced (coordinates ρ)

/-- Components in the complex topology, including for a disconnected dual centre. -/
abbrev Components := (fixedDual ρ) ⧸ Subgroup.connectedComponentOfOne (fixedDual ρ)

/-- Passage to the component group. -/
def component : fixedDual ρ →* Components ρ := QuotientGroup.mk' _

/-- The finite part of the coinvariants when `M` is finitely generated. -/
abbrev TorsionCoinvariants := ↥(Submodule.torsion ℤ (Coinvariants ρ))

/-- A fixed character descends along the coinvariant projection. -/
def onCoinvariants (κ : fixedDual ρ) : Multiplicative (Coinvariants ρ) →* ℂˣ :=
  AddMonoidHom.toMultiplicativeLeft (Coinvariants.lift ρ
    (MonoidHom.toAdditiveRight κ.val).toIntLinearMap (fun σ => by
      apply LinearMap.ext
      intro x
      exact congrArg Additive.ofMul (κ.property σ x))).toAddMonoidHom

/-- Evaluation on the torsion of the coinvariants. -/
def torsionRestriction : fixedDual ρ →* (Multiplicative (TorsionCoinvariants ρ) →* ℂˣ) where
  toFun κ := (onCoinvariants ρ κ).comp
    (Submodule.torsion ℤ (Coinvariants ρ)).subtype.toAddMonoidHom.toMultiplicative
  map_one' := by
    apply MonoidHom.ext
    intro x
    obtain ⟨y, hy⟩ := Coinvariants.mk_surjective ρ x.toAdd.val
    change onCoinvariants ρ 1 (ofAdd x.toAdd.val) = 1
    rw [← hy]
    rfl
  map_mul' κ η := by
    apply MonoidHom.ext
    intro x
    obtain ⟨y, hy⟩ := Coinvariants.mk_surjective ρ x.toAdd.val
    change onCoinvariants ρ (κ * η) (ofAdd x.toAdd.val) =
      onCoinvariants ρ κ (ofAdd x.toAdd.val) * onCoinvariants ρ η (ofAdd x.toAdd.val)
    rw [← hy]
    rfl

/-- Restriction identifies the component group with the complex dual of the torsion
in the coinvariants. This includes the case of a nonfree character module. -/
def ComponentDualityStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M] [Module.Finite ℤ M]
    (ρ : Representation ℤ Γ M),
    Finite (TorsionCoinvariants ρ) ∧ Finite (Components ρ) ∧
      ∃ e : Components ρ ≃* (Multiplicative (TorsionCoinvariants ρ) →* ℂˣ),
        ∀ κ : fixedDual ρ, e (component ρ κ) = torsionRestriction ρ κ

end Langlands.Endoscopy.LocalDuality
