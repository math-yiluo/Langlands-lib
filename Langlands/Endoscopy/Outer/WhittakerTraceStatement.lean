import Mathlib.Basic.Complex.Basic
import Langlands.Representation.Whittaker.Algebraic
import Mathlib.LinearAlgebra.Trace

/-! # The outer involution on Whittaker functionals -/

noncomputable section
namespace Langlands.Endoscopy.Outer
open Whittaker

universe g r

variable {G : Type g} [Group G] {V : Type r} [AddCommGroup V] [Module ℂ V]

/-- Conjugation preserves both the subgroup and its character. For an
involution the displayed containment already gives equality. -/
def Preserves (ε : G) (U : Subgroup G) (χ : U →* ℂˣ) : Prop :=
  ∀ u : U, ∃ v : U, ε * u.val = v.val * ε ∧ χ v = χ u

/-- The action by precomposition, for the chosen extension to the full group. -/
def pullback {ε : G} {U : Subgroup G} {χ : U →* ℂˣ} (h : Preserves ε U χ)
    (π : Representation ℂ G V) : Module.End ℂ (functionals U χ π) where
  toFun ℓ := ⟨ℓ.val.comp (π ε), by
    intro u x
    obtain ⟨v, hv, hc⟩ := h u
    change ℓ.val (π ε (π u.val x)) = (χ u : ℂ) * ℓ.val (π ε x)
    rw [← Module.End.mul_apply, ← map_mul, hv, map_mul, Module.End.mul_apply, ℓ.property v, hc]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def whittakerTrace {ε : G} {U : Subgroup G} {χ : U →* ℂˣ} (h : Preserves ε U χ)
    (π : Representation ℂ G V) : ℂ :=
  LinearMap.trace ℂ _ (pullback h π)

def AtMostOne (U : Subgroup G) (χ : U →* ℂˣ) (π : Representation ℂ G V) : Prop :=
  Subsingleton (functionals U χ π) ∨ Module.finrank ℂ (functionals U χ π) = 1

def ActsBy (ε : G) (U : Subgroup G) (χ : U →* ℂˣ) (π : Representation ℂ G V) (t : ℂ) : Prop :=
  (Subsingleton (functionals U χ π) → t = 0) ∧
  ∀ ℓ : functionals U χ π, ℓ.val.comp (π ε) = t • ℓ.val

/-- The trace is the unique scalar with the zero-space convention.
On a line it is a sign, without prescribing which sign. -/
def WhittakerTraceStatement : Prop :=
  ∀ {G : Type g} [Group G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {ε : G} {U : Subgroup G} {χ : U →* ℂˣ} (h : Preserves ε U χ)
    (π : Representation ℂ G V), ε ^ 2 = 1 → AtMostOne U χ π →
    (∀ t, ActsBy ε U χ π t ↔ t = whittakerTrace h π) ∧
    (Nontrivial (functionals U χ π) → whittakerTrace h π = 1 ∨ whittakerTrace h π = -1)

end Langlands.Endoscopy.Outer
