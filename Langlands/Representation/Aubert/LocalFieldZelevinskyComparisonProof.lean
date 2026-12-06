import Langlands.Representation.Aubert.LocalFieldZelevinskyComparisonStatement
import Langlands.Representation.Aubert.LocalFieldGradedAdjustedMultiplicativityProof
import Langlands.Representation.Aubert.LocalFieldGradedAdjustedInvolutivityProof
import Langlands.Representation.Aubert.LocalFieldSegmentExchangeProof
import Langlands.Representation.Aubert.LocalFieldSegmentMonomialSpanningProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadExistenceProof
import Mathlib.LinearAlgebra.Span.Basic

/-! Extending the segment exchange along the actual monomial span. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace Langlands.Aubert.LocalFieldGraded

open GeneralLinear
open AllFieldBZ (LocalFieldPackage)
open AllFieldBZ.LocalFieldPackage.TopologicalData
open AllFieldBZ.Classification (SegmentHeadExistenceStatement segmentHeadExistence)
open General.RationalPointFamily.GL

universe u v

/-- The Zelevinsky generator assignment determines the full endomorphism
once the actual monomials span. -/
private theorem eq_of_realizesZelevinskyExchange {K : LocalFieldPackage.{u}} (T : K.TopologicalData)
    (hX : LocalFieldBinaryProductExactLengthStatement.{u,v})
    (hHead : SegmentHeadExistenceStatement.{u,max u v} K T)
    (hSpan : Submodule.span ℤ (Set.range (segmentSocleMonomial T hX)) = ⊤)
    (f g : GradedGrothendieckGroup.{u,v} T →ₗ[ℤ] GradedGrothendieckGroup.{u,v} T)
    (hf : RealizesZelevinskyExchange T hX f) (hg : RealizesZelevinskyExchange T hX g) : f = g := by
  let := T.topology
  have hGen (A : ActualSegmentSocle.{u,v} T) :
      f (segmentSocleGenerator T A) = g (segmentSocleGenerator T A) := by
    obtain ⟨P, hP⟩ := hHead A.1
    have hL : P.HasFiniteLength := SmoothRep.hasFiniteLength_of_isIrreducible (by
      obtain ⟨_, _, hP'⟩ := hP
      exact hP'.1)
    exact (hf.2.2 A P hP hL).trans (hg.2.2 A P hP hL).symm
  apply LinearMap.ext_on hSpan
  rintro _ ⟨L, rfl⟩
  induction L with
  | nil => exact hf.1.trans hg.1.symm
  | cons A L hL =>
    change f (multiplication T hX (segmentSocleGenerator T A) (segmentSocleMonomial T hX L)) =
      g (multiplication T hX (segmentSocleGenerator T A) (segmentSocleMonomial T hX L))
    rw [hf.2.1, hg.2.1, hGen A, hL]

private theorem gradedAdjusted_segmentGenerator {F : Type u} [Field F] (T : LocalFieldData F)
    (hD : ∀ n, LocalFieldMatrixParabolicExactLength.{u,v} T n)
    (hExchange : LocalFieldSegmentExchangeStatement.{u,v})
    (A : ActualSegmentSocle.{u,max (u + 1) v} (K := LocalFieldPackage.ofField F) T)
    (P : letI : TopologicalSpace (LocalFieldPackage.ofField F).Carrier := T.topology;
      SmoothRep.{0,u,max (u + 1) v} ℂ
        (GeneralLinear A.1.degree (LocalFieldPackage.ofField F).Carrier))
    (hP : IsSegmentHead (F := LocalFieldPackage.ofField F) T A.1 P)
    (hPL : letI : TopologicalSpace (LocalFieldPackage.ofField F).Carrier := T.topology;
      P.HasFiniteLength) :
    let K := LocalFieldPackage.ofField F
    letI : TopologicalSpace K.Carrier := T.topology
    gradedAdjustedOperator.{u,v} T hD (segmentSocleGenerator.{u,max (u + 1) v} (K := K) T A) =
      inclusion.{u,max (u + 1) v} (K := K) T A.1.degree
        (finiteLengthClass.{max (u + 1) v,u} A.1.degree K.Carrier P hPL) := by
  let K := LocalFieldPackage.ofField F
  let : TopologicalSpace K.Carrier := T.topology
  let Δ := A.1
  let Z := A.2.val
  have hZ : Z.HasFiniteLength := SmoothRep.hasFiniteLength_of_isIrreducible (by
    obtain ⟨_, _, hz⟩ := A.2.property
    exact hz.1)
  let x := finiteLengthClass.{max (u + 1) v,u} Δ.degree K.Carrier Z hZ
  let y := finiteLengthClass.{max (u + 1) v,u} Δ.degree K.Carrier P hPL
  let ι := inclusion.{u,max (u + 1) v} (K := K) T Δ.degree
  let d := gradedAdjustedOperator.{u,v} T hD
  let D := localFieldMatrixAlternatingOperator.{u,v} (F := F) T Δ.degree (hD Δ.degree)
  have he : adjustOperator.{u,max (u + 1) v} (K := K) T Δ.degree D x = y :=
    (hExchange F T Δ Z P A.2.property hP hZ hPL (hD Δ.degree)).2.2.1
  change d (ι x) = ι y
  exact (gradedAdjustedOperator_homogeneous.{u,v} T hD Δ.degree x).trans (congrArg ι he)

/-- The adjusted Aubert operator is the unique endomorphism realizing
Zelevinsky’s unital multiplicative exchange on the exact graded group. -/
theorem localFieldZelevinskyComparison :
    LocalFieldZelevinskyComparisonStatement.{u,v} := by
  intro F _ T
  let K := LocalFieldPackage.ofField F
  let : TopologicalSpace K.Carrier := T.topology
  obtain ⟨hX, hD, hUnit, hMul⟩ := localFieldGradedAdjustedMultiplicativity.{u,v} F T
  obtain ⟨_, hSq⟩ := localFieldGradedAdjustedInvolutivity.{u,v} F T
  let D := gradedAdjustedOperator.{u,v} T hD
  have hHead : SegmentHeadExistenceStatement.{u,max (u + 1) v} K T :=
    segmentHeadExistence.{u,max (u + 1) v} (F := K) T
  have hs := localFieldSegmentMonomialSpanning.{u,max (u + 1) v} K T hX
  have hDsq : D.comp D = LinearMap.id := hSq
  have hDs : Function.Involutive D := fun x => LinearMap.congr_fun hDsq x
  have hZ : RealizesZelevinskyExchange.{u,max (u + 1) v} (K := K) T hX D :=
    ⟨hUnit, hMul, fun A P hP hPL =>
      gradedAdjusted_segmentGenerator.{u,v} T hD localFieldSegmentExchange A P hP hPL⟩
  exact ⟨hX, hD, hHead, hs, hDs, hZ, fun f hf =>
    eq_of_realizesZelevinskyExchange.{u,max (u + 1) v} (K := K) T hX hHead hs f D hf hZ⟩

end Langlands.Aubert.LocalFieldGraded
