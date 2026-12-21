import Langlands.Endoscopy.TwistedConjugacy
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Inflation and detection of classes for permutation tori -/

open Langlands.Endoscopy.TwistedConjugacy

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

/-- The cocycle implications of the arithmetic density inputs in Arthur III
§8. The first part detects inflation from a quotient acting on the dual torus.
The second detects the neutral class for a permutation torus by testing one
element of each conjugacy class on the coordinates it fixes. -/
def FrobeniusDetectionStatement : Prop :=
  (∀ (W : Type u) [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (Γ : Type v) [Group Γ] (π : W →* Γ), Function.Surjective π →
    ∀ (A : Type w) [CommGroup A] [TopologicalSpace A] [T2Space A]
      [MulDistribMulAction W A] [MulDistribMulAction Γ A],
      (∀ g : W, ∀ a : A, g • a = π g • a) →
      ∀ (S : Set π.ker),
        Dense ((Subgroup.closure S ⊔ commutator π.ker : Subgroup π.ker) : Set π.ker) →
        ∀ z : Cocycle W A, Continuous z.val →
          ((∀ g ∈ S, ∃ a : A, z.val g.val = a⁻¹ * (g.val • a)) ↔
            ∃! d : Cocycle Γ A, (∀ g, d.val (π g) = z.val g) ∧
              (Quotient.mk (cohomologySetoid Γ A) d = neutral Γ A ↔
                Quotient.mk (cohomologySetoid W A) z = neutral W A))) ∧
  (∀ (Γ : Type v) [Group Γ] (X : Type u) [MulAction Γ X]
    (A : Type w) [CommGroup A] [MulDistribMulAction Γ A] (e : A ≃* (X → ℂˣ)),
    (∀ g : Γ, ∀ a : A, ∀ i : X, e (g • a) i = e a (g⁻¹ • i)) →
    ∀ (R : Set Γ), (∀ g, ∃ h : Γ, h * g * h⁻¹ ∈ R) →
      ∀ z : Cocycle Γ A,
        let fixed := ∀ g ∈ R, ∀ i : X, g • i = i → e (z.val g) i = 1
        ((∀ g ∈ R, ∃ a : A, z.val g = a⁻¹ * (g • a)) ↔ fixed) ∧
          (fixed ↔ Quotient.mk (cohomologySetoid Γ A) z = neutral Γ A))

end Langlands.Stabilization.Ordinary.Local
