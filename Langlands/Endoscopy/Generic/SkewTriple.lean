import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Nilpotent.Defs

/-! # Completing a skew nilpotent to three skew operators -/

noncomputable section
namespace Langlands.Endoscopy.Generic

/-- Completion inside the infinitesimal isometry algebra, including the
zero case with three zero operators. -/
def SkewTripleStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] {A : Type} [Ring A] [Algebra F A] [FiniteDimensional F A]
    (b : A) (σ : A →ₗ[F] A) (tr : A →ₗ[F] F),
    IsUnit b → (∀ a c, σ (a * c) = σ c * σ a) →
    Function.Involutive σ → (σ b = b ∨ σ b = -b) →
    (∀ a c, tr (a * c) = tr (c * a)) → (∀ a, IsNilpotent a → tr a = 0) →
    (∀ a, (∀ c, tr (a * c) = 0) → a = 0) →
    ∀ e : A, IsNilpotent e → σ e * b + b * e = 0 →
    ∃ h f : A, σ h * b + b * h = 0 ∧ σ f * b + b * f = 0 ∧ IsNilpotent f ∧
      e * f - f * e = h ∧ h * e - e * h = (2 : F) • e ∧ h * f - f * h = -((2 : F) • f)

end Langlands.Endoscopy.Generic
