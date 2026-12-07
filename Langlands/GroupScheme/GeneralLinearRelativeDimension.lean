import Langlands.GroupScheme.GeneralLinearSmoothProof

/-! # The general linear group scheme is smooth of relative dimension `n²`

The coordinate ring of `GL_n` is the polynomial ring in the `n²` matrix entries with the
determinant inverted. The polynomial ring is standard smooth of relative dimension `n²` and a
localization away from one element is standard smooth of relative dimension `0`, so the
structure morphism of `GL_n` is smooth of relative dimension `n²`. -/

noncomputable section
universe u
open AlgebraicGeometry

namespace Langlands.GroupScheme.GeneralLinear

variable (n : Type) [Fintype n] [DecidableEq n] (R : Type u) [CommRing R]

/-- The coordinate ring of `GL_n` is standard smooth of relative dimension `n²`. -/
theorem coordinateRing_isStandardSmoothOfRelativeDimension :
    Algebra.IsStandardSmoothOfRelativeDimension (Nat.card (n × n)) R (CoordinateRing n R) := by
  have h₁ : Algebra.IsStandardSmoothOfRelativeDimension (Nat.card (n × n)) R
      (MatrixPolynomial n R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial R (n × n)
  have h₂ : Algebra.IsStandardSmoothOfRelativeDimension 0 (MatrixPolynomial n R)
      (DeterminantLocalization n R) :=
    Algebra.IsStandardSmoothOfRelativeDimension.localization_away (determinantPolynomial n R)
  have h₃ : Algebra.IsStandardSmoothOfRelativeDimension (0 + Nat.card (n × n)) R
      (DeterminantLocalization n R) := by
    have := h₁
    have := h₂
    exact Algebra.IsStandardSmoothOfRelativeDimension.trans (n := Nat.card (n × n)) (m := 0)
      (R := R) (S := MatrixPolynomial n R) (T := DeterminantLocalization n R)
  rw [zero_add] at h₃
  have := h₃
  exact Algebra.IsStandardSmoothOfRelativeDimension.of_algEquiv (n := Nat.card (n × n))
    (e := (determinantLocalizationEquiv n R).symm)

/-- **`GL_n` is smooth of relative dimension `n²`.** The structure morphism of the general
linear group scheme over any commutative ring is smooth of relative dimension `n²`. -/
def SmoothOfRelativeDimensionStatement : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n] (R : CommRingCat.{u}),
    SmoothOfRelativeDimension (Nat.card (n × n)) (groupScheme n R).X.hom

theorem smoothOfRelativeDimensionStatement : SmoothOfRelativeDimensionStatement.{u} := by
  intro n _ _ R
  change SmoothOfRelativeDimension _
    (Spec.map (CommRingCat.ofHom (algebraMap R (CoordinateRing n R))))
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension (Nat.card (n × n)))]
  apply RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso
  change (algebraMap R (CoordinateRing n R)).IsStandardSmoothOfRelativeDimension _
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact coordinateRing_isStandardSmoothOfRelativeDimension n R

end Langlands.GroupScheme.GeneralLinear
