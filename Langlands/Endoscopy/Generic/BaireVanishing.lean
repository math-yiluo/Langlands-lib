import Langlands.HarmonicAnalysis.Distribution.Basic

/-! # Vanishing for countably many compact families of symmetries -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open HarmonicAnalysis Hecke.TestFunction

universe u v

/-- A compactly parametrized family of transformations with multipliers,
closed under composition and inversion. The parameters can be redundant. -/
structure CompactSymmetries (X : Type u) [TopologicalSpace X] (A : Type v) [TopologicalSpace A] where
  act : A → X ≃ₜ X
  phase : A → ℂˣ
  continuous : Continuous (fun p : A × X => act p.1 p.2)
  smooth : IsLocallyConstant phase
  compose : ∀ a b, ∃ c, act c = (act a).trans (act b) ∧ phase c = phase a * phase b
  reverse : ∀ a, ∃ b, act b = (act a).symm ∧ phase b = (phase a)⁻¹

/-- Pointwise obstruction by a stabilizer with nontrivial multiplier suffices
when the transformations occur in countably many compact families. -/
def BaireVanishingStatement : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] {A : ℕ → Type v} [∀ n, TopologicalSpace (A n)]
    [∀ n, CompactSpace (A n)] (S : ∀ n, CompactSymmetries X (A n)),
    (∀ x, ∃ n a, (S n).act a x = x ∧ (S n).phase a ≠ 1) →
    ∀ D : Distribution X, (∀ n a f, D (pullback ((S n).act a) f) = ((S n).phase a : ℂ) * D f) →
    D = 0

end Langlands.Endoscopy.Generic
