import Langlands.Weil.Representation.CharacterLine

/-! # Classes of the pinned action on fixed lines and exchanged pairs -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open VirtualRepresentation
open scoped Classical

universe i u v

namespace SignedOrbit

/-- The eigenvalue on the nonidentity component. -/
def sign (s : Bool) : ℂ := if s then -1 else 1

/-- The two choices of eigencharacter. -/
def character {G : Type u} [Group G] [TopologicalSpace G]
    (η : G →ₜ* ℂˣ) (s : Bool) : G →ₜ* ℂˣ := if s then η else 1

/-- The matrices in an absolute root basis. The function `s` marks one member
of each moving pair, and the fixed lines with negative action. -/
structure Monomial {G : Type u} [Group G] [TopologicalSpace G] {ι : Type i}
    (A : FiniteRepresentation.{0,u,v} ℂ G) (η : G →ₜ* ℂˣ) (σ : ι → ι)
    (s : ι → Bool) (b : Module.Basis ι ℂ A) (c : ι → ℂ) : Prop where
  invol : Function.Involutive σ
  opposite : ∀ j, σ j ≠ j → s (σ j) = !(s j)
  coeff : ∀ j, c j * c (σ j) = 1
  fixed : ∀ j, σ j = j → c j = sign (s j)
  action : ∀ g j, A.representation g (b j) = if η g = 1 then b j else c j • b (σ j)

end SignedOrbit

open SignedOrbit

/-- Exact decomposition in a continuous representation group, for a
quadratic or trivial character. -/
def SignedOrbitClassStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] {ι : Type i} [Fintype ι]
    (A : FiniteRepresentation.{0,u,v} ℂ G) (hA : A.IsContinuous)
    (η : G →ₜ* ℂˣ), η ^ 2 = 1 →
    ∀ (σ : ι → ι) (s : ι → Bool) (b : Module.Basis ι ℂ A) (c : ι → ℂ),
    Monomial A η σ s b c →
    ExactGrothendieckGroup.ofRepresentation
      (fun V : FiniteRepresentation.{0,u,v} ℂ G => V.IsContinuous) ⟨A, hA⟩ =
    ∑ j, ExactGrothendieckGroup.characterClass (character η (s j))

end Langlands.Endoscopy.GenericIntertwining
