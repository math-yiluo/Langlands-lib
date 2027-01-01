import Langlands.Endoscopy.Weighted.FacetFibreLawReduction
import Langlands.Endoscopy.Weighted.FacetHeckeFormulaProof
import Langlands.Endoscopy.Weighted.FacetHeckeIndexProof

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u' w

/-- The normalized Iwasawa height laws on grade-kernel cosets agree across fields
for graded translations and compact factors with matching data. -/
theorem fibreLaw : FibreLawStatement.{i,x,y,r,u,u',w} :=
  fibreLawStatement_iff.mpr (fibreLaw_translation_of_hecke heckeFormula heckeFormula heckeIndex)

end Langlands.Endoscopy.Weighted.Facet
