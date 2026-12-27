import Langlands.Stabilization.Elliptic.AdelicTorusLocalCompatibility
import Langlands.Stabilization.Ordinary.Local.FibreLabel
import Mathlib.RepresentationTheory.Invariants
import Mathlib.LinearAlgebra.Dimension.Finrank

/-! # Localization of fibre labels at places of unchanged relative rank -/

noncomputable section

open Langlands.Endoscopy.LocalDuality

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

namespace FibreLabel

variable {Γ : Type u} [Group Γ] {X : Type v} [AddCommGroup X]
  (ρ : Representation ℤ Γ X)

/-- Rank of the fixed part of the coroot lattice. -/
def relativeRank (Y : Submodule ℤ X) : ℕ :=
  Module.finrank ℤ ↥(Y ⊓ ρ.invariants)

end FibreLabel

open FibreLabel

/-- Localization is injective at unchanged relative rank. At a place
with trivial action the whole local component group is trivial. -/
def FibreLocalizationStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [Fintype Γ] (X : Type v) [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : Representation ℤ Γ X)
    (Y : Submodule ℤ X), (∀ g, ∀ y ∈ Y, ρ g y ∈ Y) →
    ∀ (D : Type w) [Group D] [Fintype D] (σ : D →* Γ),
      ∃ π : Kappa ρ Y →* Kappa (ρ.comp σ) Y,
        (∀ κ, π (label ρ Y κ) = label (ρ.comp σ) Y (Elliptic.restrictDual ρ σ κ)) ∧
        (relativeRank (ρ.comp σ) Y = relativeRank ρ Y → Function.Injective π) ∧
        ((∀ d x, ρ (σ d) x = x) → Subsingleton (Kappa (ρ.comp σ) Y))

end Langlands.Stabilization.Ordinary.Local
