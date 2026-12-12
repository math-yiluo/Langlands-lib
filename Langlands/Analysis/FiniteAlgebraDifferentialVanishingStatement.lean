import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Decay for differential systems indexed by a finite algebra -/

set_option autoImplicit false

open Filter Topology

namespace Langlands.Analysis

universe u v

/-- Suppose a family of functions on the real line depends linearly on elements of a
finite algebra over `A` and vanishes on the extension of a cofinite ideal of `A`.
If differentiation acts by multiplication by a fixed element and all the functions
vanish at both ends of the line, the family is zero. -/
def FiniteAlgebraDifferentialVanishingStatement : Prop :=
  ∀ {A : Type u} [CommRing A] [Algebra ℂ A] {B : Type v} [CommRing B] [Algebra ℂ B]
    (p : A →ₐ[ℂ] B), p.Finite → ∀ (I : Ideal A), Module.Finite ℂ (A ⧸ I) →
    ∀ (T : B →ₗ[ℂ] (ℝ → ℂ)), (∀ a ∈ I, ∀ b : B, T (p a * b) = 0) →
    ∀ z : B, (∀ b t, HasDerivAt (T b) (T (z * b) t) t) →
    (∀ b, Tendsto (T b) atTop (𝓝 0)) → (∀ b, Tendsto (T b) atBot (𝓝 0)) → T = 0

end Langlands.Analysis
