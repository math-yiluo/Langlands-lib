import Langlands.Stabilization.Local.CompactTheta

/-! # Invariant and compact weighted characters on orbital quotients -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer Classical Finset

universe u v w x z

variable {Λ : Type w} [PartialOrder Λ] {A : Λ → Tests.{u,v}} {B : Λ → Tests.{x,z}}

/-- Compact tests `A`, almost compact tests `B`, inclusion of tests and the
ordinary and compact Levi maps. Both systems have the orbital projection on
the diagonal and vanish outside the Levi order. -/
structure CharacterMaps (A : Λ → Tests.{u,v}) (B : Λ → Tests.{x,z}) where
  incl : ∀ g, (A g).Test →ₗ[ℂ] (B g).Test
  ordinary : CompactSystem B
  compact : CompactSystem A

namespace CharacterMaps

variable (D : CharacterMaps A B)

/-- The ordinary map on compact input, with target the almost compact quotient. -/
def phi (l g : Λ) := (D.ordinary.cφ l g).comp (D.incl g)

variable [Fintype Λ]

/-- The invariant character for a fixed representation, contour and height. -/
def invariant (J : ∀ g, (B g).Test →ₗ[ℂ] ℂ) := D.ordinary.compactTheta J

/-- The compact invariant character, also used with Fourier coefficient input. -/
def compactInvariant (K : ∀ g, (A g).Test →ₗ[ℂ] ℂ) := D.compact.compactTheta K

/-- The sum of invariant characters applied to the compact comparison maps. -/
def comparison (I : CompactSystem.Row B ℂ) (θ : ∀ l, CompactSystem.Row A (B l).Q)
    (g : Λ) : (A g).Q →ₗ[ℂ] ℂ := ∑ l ∈ univ.filter (· ≤ g), (I l).comp (θ l g)

end CharacterMaps

/-- Mœglin–Waldspurger X.4.2, pp. 1183–1188. Given descent of the ordinary
character and of the comparison maps to orbital classes, the compact recursion
also descends, with the stated sum and tempered specialization. -/
def CompactComparisonStatement : Prop :=
  ∀ {Λ : Type w} [PartialOrder Λ] [Fintype Λ] {A : Λ → Tests.{u,v}} {B : Λ → Tests.{x,z}}
    (D : CharacterMaps A B) (θ : ∀ l, CompactSystem.Row A (B l).Q),
    (∀ l, D.compact.Recursion (D.phi l) (θ l)) →
    (∀ l, θ l = D.compact.compactTheta (D.phi l)) ∧
    (∀ l g, ¬ l ≤ g → θ l g = 0) ∧
    (∀ g f, θ g g ((A g).classOf f) = (B g).classOf (D.incl g f)) ∧
    (∀ (J : ∀ g, (B g).Test →ₗ[ℂ] ℂ) (I : CompactSystem.Row B ℂ),
      D.ordinary.Recursion J I →
      let K := fun g => (J g).comp (D.incl g)
      I = D.invariant J ∧ D.compact.Recursion K (CharacterMaps.comparison I θ) ∧
      D.compactInvariant K = CharacterMaps.comparison I θ) ∧
    ∀ m (τ : (B m).Q →ₗ[ℂ] ℂ),
      let J := fun g => τ.comp (D.ordinary.cφ m g)
      let K := fun g => τ.comp (D.phi m g)
      D.ordinary.Recursion J (D.invariant J) ∧ D.invariant J m = τ ∧
      (∀ g, g ≠ m → D.invariant J g = 0) ∧
      D.compact.Recursion K (D.compactInvariant K) ∧
      ∀ g, D.compactInvariant K g = τ.comp (θ m g)

end Langlands.Stabilization.Local.WeightedCharacters
