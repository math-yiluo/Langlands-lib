import Langlands.AlgebraicGeometry.EtaleAlgebraUniformPointBound
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-! # A uniform bound for nonsingular solutions of square polynomial systems -/

noncomputable section

open MvPolynomial
open scoped ENat

namespace Langlands.AlgebraicGeometry

universe u v w

variable {R : Type u} [CommRing R] {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- A solution of a square polynomial system where the formal Jacobian is invertible. -/
abbrev NonsingularPolynomialSolution (q : ι → MvPolynomial ι R)
    (K : Type w) [Field K] [Algebra R K] :=
  {x : ι → K // (∀ j, aeval x (q j) = 0) ∧
    (Matrix.of fun i j => aeval x (pderiv i (q j))).det ≠ 0}

/-- For a fixed square polynomial system over a ring, the number of nonsingular
solutions in a field algebra is bounded uniformly over all field algebras. -/
theorem exists_card_nonsingularPolynomialSolution_le (q : ι → MvPolynomial ι R) :
    ∃ b : ℕ, ∀ (K : Type w) [Field K] [Algebra R K],
      ENat.card (NonsingularPolynomialSolution q K) ≤ (b : ℕ∞) := by
  let I := Ideal.span (Set.range q)
  let B := MvPolynomial ι R ⧸ I
  let P := Algebra.PreSubmersivePresentation.naive (v := q) id Function.injective_id
  let d : B := P.jacobian
  let A := Localization.Away d
  let P' : Algebra.SubmersivePresentation R A (Unit ⊕ ι) (Unit ⊕ ι) :=
    { toPreSubmersivePresentation :=
        (Algebra.PreSubmersivePresentation.localizationAway A d).comp P
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
          Algebra.PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
        exact (IsLocalization.Away.algebraMap_isUnit d).mul
          (IsLocalization.Away.algebraMap_isUnit d) }
  have hdim : P'.dimension = 0 := by
    simp [Algebra.Presentation.dimension]
  let : Algebra.IsStandardSmoothOfRelativeDimension 0 R A :=
    P'.isStandardSmoothOfRelativeDimension hdim
  let : Algebra.Etale R A := inferInstance
  refine ⟨EtaleAlgebraPointBound.uniformBound R A, fun K _ _ => ?_⟩
  let ev (x : NonsingularPolynomialSolution q K) : B →ₐ[R] K :=
    Ideal.Quotient.liftₐ I (aeval x.val) (by
      show I ≤ RingHom.ker (aeval (R := R) x.val).toRingHom
      rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact x.property.1 j)
  have hev (x : NonsingularPolynomialSolution q K) (p : MvPolynomial ι R) :
      ev x (Ideal.Quotient.mk I p) = aeval x.val p := rfl
  have hunit (x : NonsingularPolynomialSolution q K) : IsUnit (ev x d) := by
    apply isUnit_iff_ne_zero.mpr
    dsimp only [d]
    rw [P.jacobian_eq_jacobiMatrix_det]
    change ev x (Ideal.Quotient.mk I P.jacobiMatrix.det) ≠ 0
    rw [hev]
    change (aeval (R := R) x.val).toRingHom P.jacobiMatrix.det ≠ 0
    rw [RingHom.map_det]
    convert x.property.2 using 2
    ext i j
    simp [RingHom.mapMatrix, P, Algebra.PreSubmersivePresentation.jacobiMatrix_naive]
  let evalPoint (x : NonsingularPolynomialSolution q K) : A →ₐ[R] K :=
    IsLocalization.Away.liftAlgHom d (hunit x)
  have hvar (x : NonsingularPolynomialSolution q K) (i : ι) :
      evalPoint x (algebraMap B A (Ideal.Quotient.mk I (X i))) = x.val i := by
    rw [show evalPoint x = IsLocalization.Away.liftAlgHom d (hunit x) from rfl,
      IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    change ev x (Ideal.Quotient.mk I (X i)) = x.val i
    rw [hev, aeval_X]
  have hinj : Function.Injective evalPoint := by
    intro x y heq
    apply Subtype.ext
    funext i
    rw [← hvar x, ← hvar y, heq]
  obtain ⟨hfinite, hcard⟩ := EtaleAlgebraPointBound.hom_finite_card_le (R := R) (S := A) K
  let : Fintype (A →ₐ[R] K) := Fintype.ofFinite _
  refine (ENat.card_le_card_of_injective hinj).trans ?_
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_eq_nat_card]
  exact_mod_cast hcard

/-- Nonsingular solution counts for square polynomial systems are uniformly bounded
over field algebras of the coefficient ring. -/
def NonsingularPolynomialSystemBoundStatement.{u', v', w'} : Prop :=
  ∀ {R : Type u'} [CommRing R] {ι : Type v'} [Fintype ι] [DecidableEq ι]
    (q : ι → MvPolynomial ι R), ∃ b : ℕ, ∀ (K : Type w') [Field K] [Algebra R K],
      ENat.card (NonsingularPolynomialSolution q K) ≤ (b : ℕ∞)

theorem nonsingularPolynomialSystemBound : NonsingularPolynomialSystemBoundStatement.{u, v, w} := by
  intro R _ ι _ _ q
  exact exists_card_nonsingularPolynomialSolution_le q

end Langlands.AlgebraicGeometry
