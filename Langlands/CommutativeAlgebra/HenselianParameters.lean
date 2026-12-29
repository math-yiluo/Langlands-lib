import Langlands.CommutativeAlgebra.HenselianSections
import Mathlib.Algebra.DualNumber

/-! # Selecting parameters on a smooth Henselian fibre -/

namespace Langlands.CommutativeAlgebra

universe u

open IsLocalRing

/-- A family detecting integral tangents modulo the maximal ideal contains
coordinates for the entire residue fibre, spanning the cotangent at the section. -/
def HenselianParametersStatement : Prop :=
  ∀ {R A : Type u} [CommRing R] [HenselianLocalRing R] [CommRing A]
    [Algebra R A] [Algebra.Smooth R A] (x : A →ₐ[R] R) (S : Set A),
    (∀ t : A →ₐ[R] DualNumber R, (∀ a, (t a).fst = x a) →
      (∀ a ∈ S, (t a).snd ∈ maximalIdeal R) → ∀ a, (t a).snd ∈ maximalIdeal R) →
    ∃ (n : ℕ) (f : Fin n → A), (∀ i, f i ∈ S) ∧
      Set.BijOn (fun (y : A →ₐ[R] R) i => y (f i))
        {y | ∀ a, y a - x a ∈ maximalIdeal R}
        {v | ∀ i, v i - x (f i) ∈ maximalIdeal R} ∧
      ∀ a : A, ∃ l : Fin n → R, a - algebraMap R A (x a) -
        ∑ i, algebraMap R A (l i) * (f i - algebraMap R A (x (f i))) ∈
          RingHom.ker x.toRingHom ^ 2

end Langlands.CommutativeAlgebra
