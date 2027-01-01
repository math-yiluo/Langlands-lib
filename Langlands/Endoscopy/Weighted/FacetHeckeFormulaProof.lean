import Langlands.Endoscopy.Weighted.FacetHeckeFormulaReductionProof
import Langlands.Endoscopy.Weighted.FacetHeckeOrbitProof
import Langlands.Endoscopy.Weighted.FacetIwahoriIndexProof
import Langlands.Endoscopy.Weighted.FacetBernsteinRealizationProof

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u w

/-- The normalized single-field Hecke formula for grade-kernel height probabilities. -/
theorem heckeFormula : HeckeFormulaStatement.{i,x,y,r,u,w} :=
  heckeFormulaReduction heckeOrbit iwahoriIndex bernsteinRealization

end Langlands.Endoscopy.Weighted.Facet
