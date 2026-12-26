import Langlands.Endoscopy.Weighted.FacetFaceAverageProof
import Langlands.Endoscopy.Weighted.FacetFaceLeviProof
import Langlands.Endoscopy.Weighted.FacetLeviParabolicsProof
import Langlands.Endoscopy.Weighted.FacetSubsystemLatticeProof
import Langlands.Endoscopy.Weighted.FacetSubsystemTransportProof
import Langlands.Endoscopy.Weighted.NestedParabolicProof

/-! # Paired descent from tame models and matching at the remaining positions -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u' w

/-- The paired descent for varying tests, with no denominator condition on
the position. The two image hypotheses treat opposite orders of the fields. -/
theorem faceAverage_of_matching (hH : HeightLawStatement.{i,x,y,r,u,u',w})
    (hS : FaceSplittingStatement.{i,x,y,r,u,u',w})
    (hD : DoubleCosetsStatement.{i,x,y,r,u,u',w})
    (hTL : TranslatedLawStatement.{i,x,y,r,u,u',w})
    (hF : LeviFixesStatement.{i,x,y,r,u,w}) (hF' : LeviFixesStatement.{i,x,y,r,u',w})
    (hRM : RadicalMeasureStatement.{i,x,y,r,u,u',w})
    (hLM : LeviMassStatement.{i,x,y,r,u,u',w})
    (hB : LeviBaseStatement.{i,x,y,r,u}) (hB' : LeviBaseStatement.{i,x,y,r,u'})
    (hM : TameCommonModelStatement.{i,x,y,r,u,u'})
    (hX : NonTameImageStatement.{i,x,y,r,u,u'})
    (hX' : NonTameImageStatement.{i,x,y,r,u',u}) :
    FaceAverageStatement.{i,x,y,r,u,u',w} :=
  faceAverage_of_cells hH hS faceLeviStatement faceLeviStatement
    (faceCells_of_reductions hD hTL hF hF' faceLeviStatement faceLeviStatement
      (commonReduction_of_tameModel_nonTameImage hM hX hX') hRM hLM hH
      nestedParabolic nestedParabolic leviParabolics leviParabolics hB hB'
      subsystemTransportStatement subsystemTransportStatement
      subsystemLatticeStatement subsystemLatticeStatement)

end Langlands.Endoscopy.Weighted.Facet
