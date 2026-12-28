import Langlands.Endoscopy.Weighted.FacetGeometricAssemblyProof
import Langlands.Endoscopy.Weighted.FacetSplitModelProof
import Langlands.Endoscopy.Weighted.FacetSplitSubsystemProof
import Langlands.Endoscopy.Weighted.FacetSplitRealizationProof
import Langlands.Endoscopy.Weighted.FacetTransportGenerationProof
import Langlands.Endoscopy.Weighted.FacetSplitRigidityProof
import Langlands.Endoscopy.Weighted.FacetRootsGradeProof

/-! # Standard geometric gradings in good residue characteristic -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- At positions with tame root values, in good residue characteristic, a standard
geometric cyclic grading exists for every transport realized by a chart normalized by
the words. -/
theorem standardGeometricGrading : StandardGeometricGradingStatement.{i,x,y,r,u} :=
  geometricAssemblyGood (splitModelGood_of_pieces splitWordModel splitSubsystem splitChartRank)
    splitRealization transportGeneration splitRigidity rootsGrade

/-- At positions with tame root values, in good residue characteristic, a geometric
cyclic grading exists for every transport realized by a chart normalized by the words. -/
theorem geometricGrading : GeometricGradingStatement.{r,i,x,y,u} :=
  fun hp hr hC hRt hv htame =>
    let ⟨Γ, _⟩ := standardGeometricGrading hp hr hC hRt hv htame
    ⟨Γ⟩

end Langlands.Endoscopy.Weighted.Facet
