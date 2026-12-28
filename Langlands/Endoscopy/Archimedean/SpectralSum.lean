import Langlands.Endoscopy.Archimedean.WeylTruncation

/-! # Spectral sums in the invariant Paley–Wiener space -/

namespace Langlands.Endoscopy.Archimedean.PW

universe l i x w

open Levi

/-- A family vanishes on every coordinate whose ambient type lies outside `s`. -/
def Levi.SupportedBy {L : Type l} {I : L → Type i} (P : ∀ a, Data (I a))
    {X : Type x} (μ : ∀ a, I a → X) (s : Set X) (f : Families P) : Prop :=
  ∀ y : Point P, label P μ y ∉ s → values P f y = 0

/-- Finite spectral direct sums, and unconditional convergence when bounded sets
of indices meet only finitely many types in each Levi. -/
def SpectralSumStatement : Prop :=
  ∀ {L : Type l} {I : L → Type i} (P : ∀ a, Data (I a))
    {X : Type x} (μ : ∀ a, I a → X)
    {W : Type w} [Group W] (ρ : W →* (Families P ≃L[ℂ] Families P)),
    (∀ σ, PreservesTypes P μ (ρ σ)) →
    (∀ (s : Finset X) (f : fixed P ρ), SupportedBy P μ s f.val ↔
      ∃! g : ↥s → fixed P ρ,
        (∀ x, SupportedBy P μ {x.val} (g x).val) ∧ ∑ x, g x = f) ∧
    ((∀ (a : L) (R : ℝ), (μ a '' {i | ((P a).size i : ℝ) ≤ R}).Finite) →
      (∀ f : fixed P ρ, ∃ g : X → fixed P ρ,
        (∀ x, (g x).val = project P μ {x} f.val) ∧ HasSum g f) ∧
      Dense {f : fixed P ρ | ∃ s : Finset X, SupportedBy P μ s f.val})

end Langlands.Endoscopy.Archimedean.PW
