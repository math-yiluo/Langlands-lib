import Langlands.Stabilization.Coefficient.Centre
import Mathlib.Data.ZMod.Basic

/-! # Dual centres and Tamagawa numbers for the elliptic involution -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.LocalDuality
open scoped Classical

namespace PGL2Involution

abbrev Γ := Gal(AlgebraicClosure ℚ/ℚ)

variable {N : Type} [AddCommGroup N] (ρ : Representation ℤ Γ N)

/-- The characters of the centre of the split dual SL₂. -/
def AmbientCharacters : Prop :=
  Nonempty (N ≃ₗ[ℤ] ZMod 2) ∧ ∀ σ, ρ σ = 1

/-- The lattice of the torus dual to the connected centralizer. -/
def TorusCharacters : Prop :=
  ∃ (i : AlgebraicClosure ℚ) (_ : i ^ 2 = -1) (e : N ≃ₗ[ℤ] ℤ),
    ∀ σ : Γ, ∀ m, e (ρ σ m) = if σ i = i then e m else -e m

/-- The scalar and determinant characters, or the two characters of the
restriction of scalars with the permutation action. -/
def InducedCharacters : Prop :=
  (Nonempty (N ≃ₗ[ℤ] ℤ) ∧ ∀ σ, ρ σ = 1) ∨
  ∃ (i : AlgebraicClosure ℚ) (_ : i ^ 2 = -1) (e : N ≃ₗ[ℤ] ℤ × ℤ),
    ∀ σ : Γ, ∀ m, e (ρ σ m) = if σ i = i then e m else (e m).swap

/-- Separate the component numerator and the localization denominator. -/
def Tamagawa (n : ℕ) : Prop :=
  ∃ h : IsOpen (ρ.ker : Set Γ), Nat.card (Components ρ) = n ∧
    Nat.card (kerOne ρ h) = 1 ∧ tauOne ρ h = n

end PGL2Involution

open PGL2Involution

/-- Character models exist, and the Tamagawa calculation works in any
isomorphic coordinates, in particular those of the centralizer model. -/
def PGL2TamagawaStatement : Prop :=
  AmbientCharacters (Representation.trivial ℤ Γ (ZMod 2)) ∧
  (∃ ρ : Representation ℤ Γ ℤ, TorusCharacters ρ) ∧
  InducedCharacters (Representation.trivial ℤ Γ ℤ) ∧
  (∃ ρ : Representation ℤ Γ (ℤ × ℤ), InducedCharacters ρ) ∧
  ∀ {N : Type} [AddCommGroup N] [Module.Finite ℤ N] (ρ : Representation ℤ Γ N),
    ((AmbientCharacters ρ ∨ TorusCharacters ρ) → PGL2Involution.Tamagawa ρ 2) ∧
    (InducedCharacters ρ → PGL2Involution.Tamagawa ρ 1)

end Langlands.Stabilization.Descent
