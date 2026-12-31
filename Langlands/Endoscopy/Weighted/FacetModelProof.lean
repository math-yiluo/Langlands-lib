import Langlands.Endoscopy.Weighted.FacetTameModelAssembly
import Langlands.Endoscopy.Weighted.FacetPairedReduction
import Langlands.Endoscopy.Weighted.FacetNonTameImageProof

/-! # Common full compact fixer reductions at all fixed positions -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u'

/-- Retain the reductions and the grading of the tame common model while
forgetting the topology of the two full fixers and the range equalities. -/
theorem TameCommonModelStatement.tameReduction
    (h : TameCommonModelStatement.{i,x,y,r,u,u'}) : TameReductionStatement.{i,x,y,r,u,u'} := by
  intro D W R k _ _ F _ _ _ _ A B P F' _ _ _ _ A' B' Q C E w t v N hp hr hC hE htC htE hv ht f b
  obtain ⟨M⟩ := h hp hr hC hE htC htE hv ht f b
  obtain ⟨L, hU, hV, hs⟩ := M.graded ht
  exact ⟨M.M, L, ⟨M.full.reduction⟩, ⟨M.full'.reduction⟩,
    fun d X hX y _ => hU d X hX y, fun d X hX y _ => hV d X hX y, hs⟩

/-- The full fixers of two charts with the same normalization and transport
admit common compact reductions at every fixed position. At tame root
values the common model also carries the required grading. -/
theorem commonModel : CommonModelStatement.{i,x,y,r,u,u'} :=
  commonModel_of_pieces fixedGrade fixedGrade liftGradeStatement liftGradeStatement
    fullFixerTopology fullFixerTopology
    (commonReduction_of_tameModel_nonTameImage tameCommonModel nonTameImage nonTameImage)
    tameCommonModel.tameReduction

end Langlands.Endoscopy.Weighted.Facet
