import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleProductCaseTwo
import Langlands.AllFieldBZ.Representation.Classification.CuspidalProductMirabolicSupportShiftProof
import Langlands.AllFieldBZ.Representation.Derivative.LeftMixedProductHomogeneityProof
import Langlands.AllFieldBZ.Representation.Derivative.MirabolicProductMinusRightBoundary
import Langlands.AllFieldBZ.Representation.Derivative.MirabolicProductMinusRightPhi
import Langlands.AllFieldBZ.Representation.Derivative.MirabolicProductRestriction
import Langlands.AllFieldBZ.Representation.Derivative.RightMixedProductPhiMinusDetectionProof

/-! Zelevinsky's homogeneity theorem from the single-segment and product derivative formulas. -/

namespace Langlands.AllFieldBZ.Classification

open Langlands.AllFieldBZ.Derivative LocalFieldPackage.TopologicalData
open SegmentSocleProductHomogeneityInduction SegmentSocleProductCaseTwo

universe uF uV

/-- The actual segment derivative formulas give Theorem 6.2 for any
nonarchimedean local field. -/
theorem segmentSocleProductHomogeneity_of_derivatives
    (hSegment : SegmentSocleDerivativeStatement.{uF,uV})
    (hProduct : ∀ (F : LocalFieldPackage.{uF}) (T : F.TopologicalData),
      SegmentSocleProductHighestDerivativeStatement.{uF,uV} F T)
    (F : LocalFieldPackage.{uF}) (T : F.TopologicalData) :
    SegmentSocleProductHomogeneityStatement.{uF,uV} F T := by
  intro ψ N d hd hsep
  have hlen : d.length = (d.length - 1) + 1 := by
    rcases Nat.eq_zero_or_pos d.length with h0 | h0
    · have hdegree := d.degree_sum
      have : IsEmpty (Fin d.length) := h0 ▸ Fin.isEmpty'
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hdegree
      omega
    · omega
  have hE := Mirabolic.minusExactness.{uF,max uF uV} F T
  have hLD := leftMixedProductDerivative.{uF,max uF uV} F T
  have hH := leftMixedProductHomogeneity.{uF,max uF uV} F T ψ
  have hC := cuspidalProductMirabolicSupportShift.{uF,uV} F T
  exact homogeneous_of_caseTwo T ψ hE
    (rightMixedProductPhiMinusDetection.{uF,max uF uV} F T)
    (MirabolicProductMinus.rightPhiShortExact.{uF,max uF uV} T)
    (MirabolicProductMinus.rightPhiBoundary.{uF,max uF uV} T)
    (mirabolicProductRestriction.{uF,max uF uV} F T) hLD hH hSegment
    (fun Δ D hD td ha hb hlen htd hsep hP =>
      exclusion_of_head_tail T ψ hE hLD hH hC (hProduct F T) Δ D hD td hlen htd ha hb hsep hP)
    (d.length - 1) (N + 1) d N rfl hlen hd hsep

end Langlands.AllFieldBZ.Classification
