import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Away.Basic

/-! # The Jacobian criterion for a hypersurface in a standard smooth algebra -/

universe u v

open scoped TensorProduct

namespace Langlands.RingTheory

/-- The Jacobian criterion for a hypersurface. Let `A` be a standard smooth `R`-algebra of
relative dimension `n + 1`, let `h ∈ A` and let `q` be a prime of `A` containing `h`. If the
differential `dh` is nonzero in the cotangent fibre `κ(q) ⊗[A] Ω[A⁄R]`, then there is `g ∉ q`
such that `A_g ⧸ (h)` is a standard smooth `R`-algebra of relative dimension `n`. -/
def HypersurfaceJacobianSmoothStatement : Prop :=
  ∀ (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ),
    Algebra.IsStandardSmoothOfRelativeDimension (n + 1) R A →
      ∀ (h : A) (q : Ideal A) [q.IsPrime], h ∈ q →
        (1 : q.ResidueField) ⊗ₜ[A] KaehlerDifferential.D R A h ≠ 0 →
          ∃ g : A, g ∉ q ∧
            Algebra.IsStandardSmoothOfRelativeDimension n R
              (Localization.Away g ⧸ Ideal.span {algebraMap A (Localization.Away g) h})

end Langlands.RingTheory
