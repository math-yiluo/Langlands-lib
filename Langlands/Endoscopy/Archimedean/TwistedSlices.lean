import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # Character expansion on twisted fixed point sets -/

noncomputable section
open scoped Classical

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe u v

/-- Parameter slices permuted by a finite abelian group. In the twisted
case the shift is `s ↦ s - τ s` for the automorphism `τ` of the group. -/
structure TwistedSlices where
  R : Type u
  [group : AddCommGroup R]
  [fintype : Fintype R]
  X : Type v
  [action : AddAction R X]
  shift : R →+ R
  phase : AddChar R ℂ
  domain : R → Set X
  move : ∀ r s x, x ∈ domain r → s +ᵥ x ∈ domain (r + shift s)
  space : Submodule ℂ (X → ℂ)
  translate : ∀ s : R, ∀ g ∈ space, (fun x => g (s +ᵥ x)) ∈ space

attribute [instance] TwistedSlices.group TwistedSlices.fintype TwistedSlices.action

namespace TwistedSlices

variable (S : TwistedSlices.{u,v})

/-- Slice values admitting separate extensions and satisfying twisted covariance. -/
def Compatible (F : S.R → S.X → ℂ) : Prop :=
  (∀ r, ∃ g ∈ S.space, Set.EqOn g (F r) (S.domain r)) ∧
  ∀ r s x, x ∈ S.domain r → S.phase s * F (r + S.shift s) (s +ᵥ x) = F r x

/-- The character condition on the scalar function for one compact type. -/
def IsCoefficient (β : AddChar S.R ℂ) (g : S.X → ℂ) : Prop :=
  g ∈ S.space ∧ ∀ s : S.R, ∀ x, S.phase s * β (S.shift s) * g (s +ᵥ x) = g x

end TwistedSlices

/-- Decomposition of compatible slice values into character coefficients,
including the projection to any character of a subgroup. -/
def TwistedSlicesStatement : Prop :=
  ∀ (S : TwistedSlices.{u,v}) (F : S.R → S.X → ℂ), S.Compatible F →
    ∃ g : AddChar S.R ℂ → S.X → ℂ, (∀ β, S.IsCoefficient β (g β)) ∧
      (∀ r x, x ∈ S.domain r → ∑ β, β r * g β x = F r x) ∧
      ∀ (H : AddSubgroup S.R) [Fintype H] (χ : AddChar H ℂ) (r : S.R) (x : S.X),
        (∀ h : H, x ∈ S.domain (r + h.val)) →
        (∑ β with β.compAddMonoidHom H.subtype = χ, β r * g β x) =
          (Fintype.card H : ℂ)⁻¹ * ∑ h : H, χ (-h) * F (r + h.val) x

end Langlands.Endoscopy.Archimedean.CompactTransfer
