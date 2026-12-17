import Langlands.Representation.Induction.Definitions
import Langlands.Representation.Jacquet.LocalizationExactnessStatement
import Langlands.Representation.Whittaker.Algebraic
import Mathlib.Topology.Algebra.Nonarchimedean.Basic

/-! # Whittaker heredity from a finite Bruhat decomposition -/

namespace Langlands.Whittaker
open Induction

universe g m v

section
variable {G : Type g} [Group G] [TopologicalSpace G] (P U : Subgroup G)

/-- Multiplication map parametrizing a double coset. -/
def cellMap (x : G) (a : P × U) : G := a.1 * x * a.2

/-- Finite ordered orbit decomposition, with initial unions open and the orbit
maps open onto their images. The open orbit has representative `w`. -/
def HasBruhatCells (w : G) : Prop :=
  ∃ (n : ℕ) (r : Fin (n+1) → G), r 0 = w ∧
    (∀ x : G, ∃ i, x ∈ Set.range (cellMap P U (r i))) ∧
    (∀ i j, i ≠ j → Disjoint (Set.range (cellMap P U (r i)))
      (Set.range (cellMap P U (r j)))) ∧
    (∀ i, IsOpen {x : G | ∃ j ≤ i, x ∈ Set.range (cellMap P U (r j))}) ∧
    (∀ i, IsOpenMap (Set.rangeFactorization (cellMap P U (r i))))

/-- The open orbit stabilizer projects onto the Levi unipotent subgroup
with the prescribed character. Each other stabilizer has an element
detected by `χ` acting trivially in normalized induction on the fiber. -/
def HeredityGeometry {M : Type m} [Group M] (q : P →* M)
    (δ : SmoothCharacter ℂ P) (χ : U →* ℂˣ) (Uₘ : Subgroup M) (χₘ : Uₘ →* ℂˣ) : Prop :=
  ∃ w : G, HasBruhatCells P U w ∧
    (∀ (p : P) (u : U), (p : G) * w = w * u →
      δ.toMonoidHom p = 1 ∧ ∃ h : q p ∈ Uₘ, χₘ ⟨q p, h⟩ = χ u) ∧
    (∀ m : Uₘ, ∃ (p : P) (u : U), (p : G) * w = w * u ∧ q p = m) ∧
    (∀ x : G, x ∉ Set.range (cellMap P U w) →
      ∃ (p : P) (u : U), (p : G) * x = x * u ∧
        δ.toMonoidHom p = 1 ∧ q p = 1 ∧ χ u ≠ 1)

end

/-- Connected Whittaker heredity, conditional on the Bruhat geometry.
The normalizing character and the projection are those in the induced action. -/
def BruhatHeredityStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] (P U : Subgroup G)
    {M : Type m} [Group M] (q : P →* M) (δ : SmoothCharacter ℂ P)
    (χ : U →* ℂˣ) (Uₘ : Subgroup M) (χₘ : Uₘ →* ℂˣ)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M V),
    IsClosed (P : Set G) → IsClosed (U : Set G) →
    (∃ C : Set G, IsCompact C ∧ ∀ x : G, ∃ p : P, ∃ y ∈ C, (p : G) * y = x) →
    Jacquet.Localization.IsLimitOfCompactSubgroups U → IsOpen (χ.ker : Set U) →
    HeredityGeometry P U q δ χ Uₘ χₘ → IsSmooth (π.comp q) →
    Nonempty (functionals Uₘ χₘ π ≃ₗ[ℂ]
      functionals U χ (normalizedSmoothInduced P δ (π.comp q)))

end Langlands.Whittaker
