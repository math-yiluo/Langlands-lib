import Langlands.Endoscopy.CoTempered.MixedBinary
import Langlands.Endoscopy.CoTempered.MixedPairSigned
import Langlands.Endoscopy.CoTempered.MixedPresentedDual
import Langlands.Endoscopy.CoTempered.MixedRight
import Langlands.Representation.Classification.JuxtaposedSwapFromLibrary

/-! # The ordinary terminal comparison on the ordered half twists -/

noncomputable section
namespace Langlands.Endoscopy
open GeneralLinear Langlands.Classification Langlands.Derivative
open Aubert.ActualCutComplex TwistedAubert TwistedAubert.GLComplex
universe u v
set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] {a b e n : ℕ}

namespace TwistedAubert.GLComplex.Diagonal
open JuxtaposedShuffle
variable {E : PadicField.{u} p} {D : E.TopologicalData}

private theorem castInduction (h : a = n) (S : BlockShape a)
    (P : letI := D.topology; ∀ t, SmoothRep.{0,u,max u v} ℂ (GeneralLinear (S.size t) E.Carrier)) :
    letI := D.topology
    (generalLinearRankCast D h).obj ((D.normalizedProductInductionFunctor S).obj P) =
      (D.normalizedProductInductionFunctor (S.rankCast h)).obj P := by
  subst n
  rfl

/-- In the original induction the positive half twist occurs first. -/
theorem pair_induced (Γ : D.Segment.{max u v,u})
    (γ : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear Γ.degree E.Carrier)) :
    letI := D.topology
    (pair Γ γ).induced =
      (generalLinearRankCast D (two_mul Γ.degree).symm).obj
        ((D.binaryNormalizedProductFunctor Γ.degree Γ.degree).obj
          (D.segmentFactor γ (1/2), D.segmentFactor γ (-(1/2)))) := by
  let := D.topology
  let r := Γ.degree
  let hr := Γ.degree_pos
  let P := D.segmentFactor γ (1/2)
  let Q := D.segmentFactor γ (-(1/2))
  rw [BinaryProductBridge.binaryNormalizedProductFunctor_obj_eq_twoBlocks E D hr hr,
    castInduction]
  have h := productFunctor_obj_eq_of_heq (T := D) (twoBlocks_rankCast_eq_uniform hr)
    _ _ (twoBlockFactors_heq hr P Q)
  refine Eq.trans ?_ h.symm
  change (D.normalizedProductInductionFunctor (BlockShape.uniform 2 r hr)).obj
    (fun i => D.segmentFactor γ (((2 : ℝ) - 1) / 2 - (i : ℕ))) = _
  apply congrArg (D.normalizedProductInductionFunctor (BlockShape.uniform 2 r hr)).obj
  funext i
  change Fin 2 at i
  fin_cases i
  · change D.segmentFactor γ (((2 : ℝ) - 1) / 2 - (0 : ℕ)) = D.segmentFactor γ (1 / 2)
    norm_num
  · change D.segmentFactor γ (((2 : ℝ) - 1) / 2 - (1 : ℕ)) = D.segmentFactor γ (-(1 / 2))
    norm_num

end TwistedAubert.GLComplex.Diagonal

namespace CoTempered.MixedOperators
open NormalizedIntertwining Langlands.LocalFactor CommonClosure
variable {F : PadicField.{u} p} {E : Extension F}

/-- The zero-parameter model identifies with the binary product on the given rank. -/
def pairModelZeroEquiv (ha : 0 < a) (hb : 0 < b) (h : a+b = n)
    (P : MixedSign.Space.{u,max u v} F E a) (Q : MixedSign.Space.{u,max u v} F E b) :
    letI := (fieldData F E).topology
    (pairModel ha hb h P Q 0 0).representation.Equiv
      ((generalLinearRankCast (fieldData F E) h).obj
        (((fieldData F E).binaryNormalizedProductFunctor a b).obj (P,Q))).representation := by
  subst n
  letI := (fieldData F E).topology
  have hz : (![0,0] : Fin 2 → ℂ) = 0 := by funext i; fin_cases i <;> rfl
  unfold pairModel
  rw [hz]
  exact binaryZeroEquiv (fieldData F E) ha hb P Q

/-- The two complex twists at real exponents are exactly the two real
segment factors, in the same order. -/
theorem pairModel_ofReal (ha : 0 < a) (hb : 0 < b) (h : a+b = n)
    (P : MixedSign.Space.{u,max u v} F E a) (Q : MixedSign.Space.{u,max u v} F E b)
    (s t : ℝ) : letI := (fieldData F E).topology
    let D := fieldData F E
    pairModel ha hb h P Q s t =
      (generalLinearRankCast D h).obj ((D.binaryNormalizedProductFunctor a b).obj
        (D.segmentFactor P s, D.segmentFactor Q t)) := by
  subst n
  let := (fieldData F E).topology
  let D := fieldData F E
  change induced D (Shahidi.twoBlocks a b ha hb) (twoBlockFactors ha hb P Q) ![s,t] =
    (D.binaryNormalizedProductFunctor a b).obj (D.segmentFactor P s, D.segmentFactor Q t)
  rw [BinaryProductBridge.binaryNormalizedProductFunctor_obj_eq_twoBlocks _ D ha hb]
  apply congrArg (D.normalizedProductInductionFunctor (Shahidi.twoBlocks a b ha hb)).obj
  funext i
  change Fin 2 at i
  fin_cases i
  · change SmoothRep.twist (D.determinantComplexPower a (s : ℂ))
      (D.isOpen_ker_determinantComplexPower a s) P = D.segmentFactor P s
    congr 1
    exact D.determinantComplexPower_ofReal a s
  · change SmoothRep.twist (D.determinantComplexPower b (t : ℂ))
      (D.isOpen_ker_determinantComplexPower b t) Q = D.segmentFactor Q t
    congr 1
    exact D.determinantComplexPower_ofReal b t

theorem halfPair_eq (he : 0 < e) (h₀ : e+e = b) (B : MixedSign.Space.{u,max u v} F E e) :
    letI := (fieldData F E).topology
    let D := fieldData F E
    halfPair he h₀ B = (generalLinearRankCast D h₀).obj
      ((D.binaryNormalizedProductFunctor e e).obj
        (D.segmentFactor B (-(1/2)), D.segmentFactor B (1/2))) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] using pairModel_ofReal he he h₀ B B (-(1/2)) (1/2)

open PadicField.TopologicalData in
/-- The standard middle of the linked sequence is terminally dual to the
ordered pair of half twists of the segment socle, in both directions. -/
theorem presentedHalfPair (op : TerminalProductStatement.{u,v})
    (Γ : (fieldData F E).Segment.{max u v,u})
    (γ : MixedSign.Space.{u,max u v} F E Γ.degree)
    (hγ : (fieldData F E).IsSegmentHead Γ γ)
    (he : 0 < e) (h₀ : e+e = b) (B : MixedSign.Space.{u,max u v} F E e)
    (d : e = Γ.degree) (m : 2 * Γ.degree = b)
    (hB : letI := (fieldData F E).topology
      (fieldData F E).IsSegmentSocle Γ ((generalLinearRankCast (fieldData F E) d).obj B)) :
    letI := (fieldData F E).topology
    let k := supportDegree (spehSegmentMultisegment Γ 2)
    PresentedDual.{u,v} (fieldData F E)
      ((generalLinearRankCast (fieldData F E) m).obj (Diagonal.pair Γ γ).induced)
      (halfPair he h₀ B) k k := by
  subst e
  subst m
  let := (fieldData F E).topology
  have hp := PresentedDual.segment.{u,v} Γ hγ hB (1/2)
  have hn := PresentedDual.segment.{u,v} Γ hγ hB (-(1/2))
  have h := hp.product hn op he he h₀ h₀
  have hk : supportDegree (spehSegmentMultisegment Γ 2) =
      Γ.length - 1 + (Γ.length - 1) + 1 := by
    rw [supportDegree_pair]
    have := Γ.length_pos
    omega
  dsimp only
  rw [hk, Diagonal.pair_induced, halfPair_eq]
  exact h

end CoTempered.MixedOperators
end Langlands.Endoscopy
