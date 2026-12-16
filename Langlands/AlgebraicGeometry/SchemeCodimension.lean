import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Properties

/-! # Codimension of loci and uniform bounds under flat pullback -/

open AlgebraicGeometry CategoryTheory
open scoped ENat

universe u v

namespace Langlands.AlgebraicGeometry

/-- Infimum of the codimensions of scheme points. The empty locus has codimension `⊤`. -/
noncomputable def schemeCodim {X : Scheme.{u}} (S : Set X) : ℕ∞ :=
  ⨅ x ∈ S, Order.coheight x

/-- The pointwise and locus bounds for flat morphisms, allowing further restriction
on the source. -/
def FlatCodimensionStatement : Prop :=
  ∀ (P X : Scheme.{u}) (p : P ⟶ X) [Flat p],
    (∀ x : P, Order.coheight (p x) ≤ Order.coheight x) ∧
    ∀ (S : Set X) (T : Set P), T ⊆ p ⁻¹' S → schemeCodim S ≤ schemeCodim T

/-- Pointwise eventual lower bounds on indexed loci become simultaneous on every
finite initial segment after flat pullback. The degree may be negative. -/
def UniformFlatCodimensionStatement : Prop :=
  ∀ (D : Type v) (deg : D → ℤ) (X P : D → Scheme.{u}) (p : ∀ d, P d ⟶ X d),
    (∀ d, Flat (p d)) → ∀ (S : ∀ d, ℕ → Set (X d)) (T : ∀ d, ℕ → Set (P d)),
    (∀ d i, T d i ⊆ (p d) ⁻¹' S d i) →
    (∀ i : ℕ, ∃ N : ℕ, ∀ d, (N : ℤ) < deg d → (i : ℕ∞) ≤ schemeCodim (S d i)) →
    ∀ b : ℕ, ∃ N : ℕ, ∀ d, (N : ℤ) < deg d →
      (∀ i ≤ b, (i : ℕ∞) ≤ schemeCodim (T d i)) ∧
      (∀ i : ℕ, schemeCodim (T d i) < (i : ℕ∞) → b < i)

end Langlands.AlgebraicGeometry
