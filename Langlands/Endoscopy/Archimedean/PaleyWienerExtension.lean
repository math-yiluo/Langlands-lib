import Langlands.Endoscopy.Archimedean.PaleyWienerDecomposition

/-! # Invariant extension on parameter subsets -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean.PW

universe u

/-- On `D`, the restrictions of the `H`-invariant ambient polynomials are
also restrictions of `W`-invariant polynomials. -/
def ReflectionAction.LiftsPolynomials {n : ℕ} {W : Type u} [Group W]
    (A : ReflectionAction n W) (H : Subgroup W) (D : Set (Parameter n)) : Prop :=
  ∀ p ∈ polynomialFns n, (∀ h ∈ H, ∀ z, p (A.act h z) = p z) →
    ∃ q ∈ polynomialFns n, A.Invariant q ∧ Set.EqOn q p D

/-- An ordinary extension of invariant data gives an invariant extension
at the same radius provided invariant polynomials lift on the subset. -/
def PaleyWienerExtensionStatement : Prop :=
  ∀ (n : ℕ) (W : Type u) [Group W] [Fintype W] (A : ReflectionAction n W)
    (m : ℕ) (_ : A.OrbitKernel m) (H : Subgroup W) (D : Set (Parameter n)),
    (∀ h ∈ H, Set.MapsTo (A.act h) D D) → A.LiftsPolynomials H D →
    ∀ (r : ℝ), 0 ≤ r → ∀ F : Parameter n → ℂ,
      (∀ h ∈ H, ∀ z ∈ D, F (A.act h z) = F z) →
      (∃ f, IsSlice r f ∧ Set.EqOn f F D) →
      ∃ g, IsSlice r g ∧ A.Invariant g ∧ Set.EqOn g F D

end Langlands.Endoscopy.Archimedean.PW
