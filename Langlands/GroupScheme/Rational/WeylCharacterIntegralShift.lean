import Langlands.GroupScheme.Rational.WeylCharacterFormula
import Langlands.GroupScheme.Rational.FreudenthalMultiplicityProof

/-! # The shifted Weyl character identity at a rational torus point -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.SplitPinning

open LinearAlgebra.WeylCharacter

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

private def integralCharacterEvaluation (s : rationalPoints p.torus.toGrp) :
    AddMonoidAlgebra ℤ (characterLattice p.torus) →+* k :=
  (SplitCharacterPoint.pointLift (MatrixRepresentation.rationalAffinePoint s)).toRingHom.comp
    (AddMonoidAlgebra.mapRingHom _ (Int.castRingHom k))

/-- The Weyl alternant of a weight evaluated at a rational point of the split torus. -/
def rationalAlternant (s : rationalPoints p.torus.toGrp) (δ : characterLattice p.torus) : k :=
  integralCharacterEvaluation p s (alternant p.rootDatum δ)

theorem rationalAlternant_eq_finsum (s : rationalPoints p.torus.toGrp)
    (δ : characterLattice p.torus) :
    p.rationalAlternant s δ =
      ∑ᶠ w : LinearAlgebra.DominantTriangular.reflectionGroup p.rootDatum,
        ((LinearMap.det w.val.toLinearMap : ℤ) : k) *
          (rationalCharacterEval
            ((rationalCharacters.equivCharacterLattice p.torus).symm (w.val δ)) s : k) := by
  classical
  let _ := Fintype.ofFinite (LinearAlgebra.DominantTriangular.reflectionGroup p.rootDatum)
  rw [rationalAlternant, alternant_eq_sum, finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp [integralCharacterEvaluation, p.value_rationalAffinePoint]

private theorem integralCharacterEvaluation_weightMultiplicity [CharZero k] {n : ℕ}
    (r : MatrixRepresentation G (Fin n)) (s : rationalPoints p.torus.toGrp) :
    integralCharacterEvaluation p s (AddMonoidAlgebra.ofCoeff (p.weightMultiplicity r)) =
      Matrix.trace (r.rationalMatrix (s ≫ p.inclusion.hom.hom) : Matrix (Fin n) (Fin n) k) := by
  let f := AddMonoidAlgebra.mapRingHom (characterLattice p.torus) (Int.castRingHom k)
  have h : (f (AddMonoidAlgebra.ofCoeff (p.weightMultiplicity r))).coeff =
      p.formalCharacter r := by
    ext μ
    simp only [f, AddMonoidAlgebra.coeff_mapRingHom, Int.coe_castRingHom,
      weightMultiplicity_apply, Int.cast_natCast, formalCharacter_apply]
  change SplitCharacterPoint.pointLift (MatrixRepresentation.rationalAffinePoint s)
    (f (AddMonoidAlgebra.ofCoeff (p.weightMultiplicity r))) = _
  rw [p.pointLift_rationalAffinePoint, h]
  exact p.formalCharacter_sum_eq_trace r s

/-- The integral-shift Weyl character identity evaluated at a rational torus point,
with the character given by the trace of the rational matrix action. -/
abbrev WeylCharacterIntegralShiftTraceStatement [CharZero k] : Prop :=
  ∀ (δ : characterLattice p.torus),
    (∀ a : p.base.support, p.rootDatum.toLinearMap δ (p.rootDatum.coroot a) = 1) →
    ∀ (n : ℕ) (r : MatrixRepresentation G (Fin n)) (lam : characterLattice p.torus)
      (s : rationalPoints p.torus.toGrp), p.IsHighestWeight r lam →
      p.rationalAlternant s δ *
          Matrix.trace (r.rationalMatrix (s ≫ p.inclusion.hom.hom) : Matrix (Fin n) (Fin n) k) =
        p.rationalAlternant s (lam + δ)

theorem weylCharacterIntegralShiftTrace [CharZero k] :
    p.WeylCharacterIntegralShiftTraceStatement := by
  intro δ hδ n r lam s hlam
  have h := p.alternant_mul_weightMultiplicity_of_freudenthal r
    freudenthalMultiplicityStatement hδ hlam
  have he := congrArg (integralCharacterEvaluation p s) h
  rw [map_mul, p.integralCharacterEvaluation_weightMultiplicity r s] at he
  exact he

end Langlands.GroupScheme.SplitPinning
