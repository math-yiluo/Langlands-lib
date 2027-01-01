import Langlands.Endoscopy.Weighted.FacetHeightLawAssembly
import Langlands.Endoscopy.Weighted.FacetKernelRefinementProof
import Langlands.Endoscopy.Weighted.FacetInclusionImageProof
import Langlands.Endoscopy.Weighted.FacetHeckeIndexProof
import Langlands.Endoscopy.Weighted.FacetHeckeFormulaReductionProof
import Langlands.Endoscopy.Weighted.FacetHeckeOrbitProof
import Langlands.Endoscopy.Weighted.FacetIwahoriIndexProof
import Langlands.Endoscopy.Weighted.FacetBernsteinRealizationProof

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u u' w

/-- The normalized joint law of the Iwasawa height and the permutation
of an enclosing grade agrees in the two realizations. -/
theorem outerMassStatement : OuterMassStatement.{i,x,y,r,u,u',w} :=
  outerMass_of_inputs kernelRefinement kernelRefinement
    (fibreLawStatement_iff.mpr (fibreLaw_translation_of_hecke
      (heckeFormulaReduction heckeOrbit iwahoriIndex bernsteinRealization)
      (heckeFormulaReduction heckeOrbit iwahoriIndex bernsteinRealization)
      heckeIndex)) inclusionImage

end Langlands.Endoscopy.Weighted.Facet
