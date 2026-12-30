import Langlands.Endoscopy.Weighted.FacetKernelSpecialLift

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u w

/-- Refinement by the enclosing grade preserves the height law on every coset. -/
theorem kernelRefinement : KernelRefinementStatement.{i,x,y,r,u,w} :=
  kernelRefinement_of_specialLift kernelSpecialLift

end Langlands.Endoscopy.Weighted.Facet
