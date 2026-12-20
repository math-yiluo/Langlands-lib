import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.Group.Hom.Defs

/-! # Square scaling of a skew nilpotent -/

noncomputable section
namespace Langlands.Endoscopy.Generic
universe g

/-- A subgroup containing all unipotent isometries realizes the square
scalings of a skew nilpotent by conjugation. -/
def SkewConjugationStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {A : Type} [Ring A] [Algebra F A] [FiniteDimensional F A]
    {G : Type g} [Group G] (b : A) (σ : A →ₗ[F] A) (tr : A →ₗ[F] F) (ρ : G →* A),
    IsUnit b → σ 1 = 1 → (∀ a c, σ (a * c) = σ c * σ a) →
    Function.Involutive σ → (σ b = b ∨ σ b = -b) →
    (∀ a c, tr (a * c) = tr (c * a)) → (∀ a, IsNilpotent a → tr a = 0) →
    (∀ a, (∀ c, tr (a * c) = 0) → a = 0) →
    (∀ u, IsNilpotent (u - 1) → σ u * b * u = b → u ∈ Set.range ρ) →
    ∀ e : A, IsNilpotent e → σ e * b + b * e = 0 →
    ∀ t : Fˣ, ∃ g : G, ρ g * e = ((t : F) ^ 2 • e) * ρ g

end Langlands.Endoscopy.Generic
