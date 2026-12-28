import Langlands.Endoscopy.GenericIntertwining.SplitBCArthurInverseReduction
import Langlands.Endoscopy.GenericIntertwining.ClassicalModelInverseProof
import Langlands.Endoscopy.GenericIntertwining.SplitBCNormalizedConjugationProof

/-! # Inverses of Arthur's normalized Weyl operators on `Sp_{2n}` and `SO_{2n+1}` -/

namespace Langlands.Endoscopy.GenericIntertwining

universe u v a y

/-- The inverse case of AGIKMS, Proposition 1.7.2, for Arthur's normalized operators. -/
theorem splitBCArthurInverse : SplitBCArthurInverseStatement.{u,v,a,y} :=
  splitBCArthurInverse_of_inputs classicalModelInverse.{u,v,a,u,u,y}
    splitBCNormalizedConjugation.{u,v,y}

end Langlands.Endoscopy.GenericIntertwining
