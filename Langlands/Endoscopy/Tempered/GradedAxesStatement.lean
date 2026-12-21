import Langlands.Endoscopy.Tempered.IsotropicChainStatement
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Coordinates for a self-dual weight filtration -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.Matrix

universe u v

/-- The part of an integer grading of weight at least `a`. -/
def gradeAtLeast {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (W : ℤ → Submodule F V) (a : ℤ) : Submodule F V :=
  ⨆ i : {i : ℤ // a ≤ i}, W i.val

/-- A single group element straightens every step of the weight
filtration. The resulting integer weights are opposite on paired axes
and zero on the anisotropic middle. -/
def GradedAxesStatement : Prop :=
  ∀ {G : Type u} [Group G] {F : Type v} [Field F] {N r : ℕ} {τ : _root_.RingInvo F}
    {ε : ℤˣ} (C : IsotropicFlagCoordinates G F N r τ ε) (K : Subgroup G),
    C.ReducesLines K → C.B.Nondegenerate →
    (∀ z : Fin N → F, C.B z z = 0 → (∀ j : Fin N, j.val < r → z j = 0 ∧ z j.rev = 0) →
      z = 0) →
    ∀ W : ℤ → Submodule F (Fin N → F), (⨆ i, W i) = ⊤ → iSupIndep W →
      (∀ i j, i + j ≠ 0 → ∀ x ∈ W i, ∀ y ∈ W j, C.B x y = 0) →
      ∃ k : K, ∃ d : Fin N → ℤ, (∀ j, d j.rev = -d j) ∧
        (∀ j, r ≤ j.val → r ≤ j.rev.val → d j = 0) ∧
        ∀ a : ℤ, ∀ x : Fin N → F, x ∈ gradeAtLeast W a ↔
          ∀ j, d j < a → ((C.ρ k.val).val *ᵥ x) j = 0

end Langlands.Endoscopy.Tempered
