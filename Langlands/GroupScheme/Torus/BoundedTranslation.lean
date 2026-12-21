import Langlands.GroupScheme.Torus.AffineDiagonalizableTranslation
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.LinearAlgebra.FreeModule.Basic

/-! # Bounding affine points by split torus translation -/

universe u
open CategoryTheory
open Langlands.CommutativeAlgebra.StronglyGraded

namespace Langlands.GroupScheme.CharacterAction

/-- For a strongly graded action, bounded values on invariants suffice to
bound all values after translating by a character. The translating element
can be taken to be an `n`-th power when the group of units modulo bounded
units is `n`-divisible. -/
def BoundedTranslationStatement : Prop :=
  ∀ {R : CommRingCat.{u}} {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
    {A : CommAlgCat.{u} R} (a : Action (M := M) A),
    IsStrong (c := (coaction a).hom.toRingHom) →
    ∀ (L : Type u) [Field L] [Algebra R L] (O : ValuationSubring L)
      (B : Subring (ℕ → L)) (n : ℕ),
      (∀ z : ℕ → L, (∀ i, z i ∈ O) → z ∈ B) →
      (∀ x : (ℕ → L)ˣ, ∃ y : (ℕ → L)ˣ,
        ((y ^ n * x⁻¹ : (ℕ → L)ˣ) : ℕ → L) ∈ B ∧ ((x * (y ^ n)⁻¹ : (ℕ → L)ˣ) : ℕ → L) ∈ B) →
      ∀ g : A ⟶ CommAlgCat.of R (ℕ → L),
        (∀ z ∈ degreeZero (c := (coaction a).hom.toRingHom), g.hom z ∈ B) →
        ∃ t : Multiplicative M →* (ℕ → L)ˣ, ∀ z : A, (a.act (t ^ n) g).hom z ∈ B

end Langlands.GroupScheme.CharacterAction
