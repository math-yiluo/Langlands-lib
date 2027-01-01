import Langlands.Endoscopy.Weighted.FacetHeightHecke
import Langlands.Endoscopy.Weighted.FacetHeckeFormulaReductionProof
import Langlands.Endoscopy.Weighted.FacetHeckeOrbitProof
import Langlands.Endoscopy.Weighted.FacetIwahoriIndexProof
import Langlands.Endoscopy.Weighted.FacetBernsteinRealizationProof
import Langlands.Endoscopy.Weighted.FacetHeckeIndexProof
import Langlands.Endoscopy.Weighted.FacetIwahoriLiftProof

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u' w

/-- Comparison of normalized compact volumes, joint Iwasawa height and
grade actions, and translated height probabilities over two local fields. -/
theorem heightLaw : HeightLawStatement.{i,x,y,r,u,u',w} :=
  heightLaw_of_hecke
    (heckeFormulaReduction heckeOrbit iwahoriIndex bernsteinRealization)
    (heckeFormulaReduction heckeOrbit iwahoriIndex bernsteinRealization)
    heckeIndex iwahoriWeylLift

end Langlands.Endoscopy.Weighted.Facet
