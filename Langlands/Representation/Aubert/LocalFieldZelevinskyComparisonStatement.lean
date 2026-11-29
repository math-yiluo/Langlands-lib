import Langlands.Representation.Aubert.LocalFieldGradedAdjustedOperator
import Langlands.Representation.Aubert.LocalFieldSegmentMonomialSpanningStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadExistenceStatement

/-! The whole graded comparison with Zelevinsky's characterized endomorphism. -/

namespace Langlands.Aubert.LocalFieldGraded

open GeneralLinear
open AllFieldBZ (LocalFieldPackage)
open AllFieldBZ.Classification (SegmentHeadExistenceStatement)
open AllFieldBZ.LocalFieldPackage.TopologicalData
open General.RationalPointFamily.GL

universe u v

/-- Zelevinsky's unit, product and segment exchange requirements on an
endomorphism of the actual graded group. -/
def RealizesZelevinskyExchange {K : LocalFieldPackage.{u}} (T : K.TopologicalData)
    (h : LocalFieldBinaryProductExactLengthStatement.{u,v})
    (f : GradedGrothendieckGroup.{u,v} T →ₗ[ℤ] GradedGrothendieckGroup.{u,v} T) : Prop :=
  letI := T.topology
  let m := multiplication T h
  f (unit T) = unit T ∧
    (∀ x y, f (m x y) = m (f x) (f y)) ∧
    ∀ (A : ActualSegmentSocle.{u,v} T)
      (P : SmoothRep.{0,u,max u v} ℂ (GeneralLinear A.1.degree K.Carrier)),
      T.IsSegmentHead A.1 P → ∀ hP : P.HasFiniteLength,
        f (segmentSocleGenerator T A) =
          inclusion T A.1.degree (finiteLengthClass A.1.degree K.Carrier P hP)

/-- The adjusted Aubert operator is the involutive unital multiplicative
endomorphism with Zelevinsky's effect on the actual segment generators.
Special-head existence and monomial spanning are part of the result. -/
def LocalFieldZelevinskyComparisonStatement : Prop :=
  ∀ (F : Type u) [Field F] (T : LocalFieldData F),
    let K := LocalFieldPackage.ofField F
    letI : TopologicalSpace K.Carrier := T.topology
    ∃ (hX : LocalFieldBinaryProductExactLengthStatement.{u,max (u + 1) v})
      (hD : ∀ n, LocalFieldMatrixParabolicExactLength.{u,v} T n),
      let D := gradedAdjustedOperator.{u,v} T hD
      SegmentHeadExistenceStatement.{u,max (u + 1) v} K T ∧
        Submodule.span ℤ (Set.range (segmentSocleMonomial (K := K) T hX)) = ⊤ ∧
        Function.Involutive D ∧ RealizesZelevinskyExchange (K := K) T hX D ∧
        ∀ f, RealizesZelevinskyExchange (K := K) T hX f → f = D

end Langlands.Aubert.LocalFieldGraded
