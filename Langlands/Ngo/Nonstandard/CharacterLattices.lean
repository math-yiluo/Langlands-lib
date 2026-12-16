import Langlands.Endoscopy.Nonstandard.PairedRootData
import Mathlib.GroupTheory.Commensurable

/-! # The two character lattice indices for a nonstandard pair -/

noncomputable section

open scoped TensorProduct
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

/-- The image of the first character lattice in its rationalization. -/
def firstLattice (A : BasedDatum) : AddSubgroup A.XQ :=
  (ratMap A.X).toAddMonoidHom.range

/-- The image of the second character lattice under rational pullback. -/
def secondLattice {A B : BasedDatum} (ψ : Isogeny A B) : AddSubgroup A.XQ :=
  (ψ.pull.toLinearMap.toAddMonoidHom.comp (ratMap B.X).toAddMonoidHom).range

/-- Index of the intersection in the first lattice. -/
def firstIndex {A B : BasedDatum} (ψ : Isogeny A B) : ℕ :=
  (secondLattice ψ).relIndex (firstLattice A)

/-- Index of the intersection in the transported second lattice. -/
def secondIndex {A B : BasedDatum} (ψ : Isogeny A B) : ℕ :=
  (firstLattice A).relIndex (secondLattice ψ)

/-- Ngô §1.12.5, goodness relative to the rational isogeny alone. -/
def GoodPrime {A B : BasedDatum} (ψ : Isogeny A B) (p : ℕ) : Prop :=
  p.Prime ∧ ¬ p ∣ firstIndex ψ ∧ ¬ p ∣ secondIndex ψ

/-- Comparison with Halleck-Dubé Definition 17.4, before imposing group conditions. -/
def PadicComparisonStatement {A B : BasedDatum} (ψ : Isogeny A B) (p : ℕ)
    [Fact p.Prime] : Prop :=
  GoodPrime ψ p ↔ ψ.LatticeCompatible p

/-- Both rational maps on characters can be cleared by the same prime-to-p integer. -/
def DenominatorStatement {A B : BasedDatum} (ψ : Isogeny A B) (p : ℕ) : Prop :=
  GoodPrime ψ p → ∃ (n : ℕ) (f : B.X →ₗ[ℤ] A.X) (g : A.X →ₗ[ℤ] B.X),
    ¬ p ∣ n ∧
    (∀ x, ratMap A.X (f x) = n • ψ.pull (ratMap B.X x)) ∧
    (∀ y, ratMap B.X (g y) = n • ψ.pull.symm (ratMap A.X y))

/-- A pullback after scalar extension must agree on the intersection of the lattices. -/
def IdentifiesCharacters {A B : BasedDatum} (ψ : Isogeny A B) {R : Type*} [CommRing R]
    (e : (R ⊗[ℤ] B.X) ≃ₗ[R] (R ⊗[ℤ] A.X)) : Prop :=
  ∀ (x : B.X) (y : A.X), ψ.pull (ratMap B.X x) = ratMap A.X y →
    e (1 ⊗ₜ[ℤ] x) = 1 ⊗ₜ[ℤ] y

/-- The split linear step of Ngô Lemma 1.12.6 over any ring inverting both indices. -/
def CharacterComparisonStatement {A B : BasedDatum} (ψ : Isogeny A B)
    (R : Type*) [CommRing R] : Prop :=
  IsUnit (firstIndex ψ : R) → IsUnit (secondIndex ψ : R) →
    ∃! e : (R ⊗[ℤ] B.X) ≃ₗ[R] (R ⊗[ℤ] A.X), IdentifiesCharacters ψ e

end Langlands.Ngo.Nonstandard
