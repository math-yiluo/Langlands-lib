import Langlands.Endoscopy.GenericIntertwining.ClassicalModelInverseReduction
import Langlands.Endoscopy.GenericIntertwining.ClassicalModelProductProof

/-! # The inverse law on the p-adic matrix models of the classical groups -/

namespace Langlands.Endoscopy.GenericIntertwining

universe u v a l g d

/-- The two normalized operators for inverse Weyl elements fix every section in composition. -/
theorem classicalModelInverse : ClassicalModelInverseStatement.{u,v,a,l,g,d} :=
  classicalModelInverse_of_product classicalModelProduct

end Langlands.Endoscopy.GenericIntertwining
