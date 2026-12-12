import Langlands.Algebra.HarishChandra.HarishChandraIsomorphismProof
import Langlands.Representation.RealReductive.HarishChandraParameterExistenceReductionProof

/-!
# Every central character has a Harish-Chandra parameter
-/

namespace Langlands.RealReductive

universe u

/-- Every algebra character of the center of `U(𝔤)` has a Harish-Chandra parameter on a split
Cartan subalgebra (Knapp 1986, Proposition 8.21). -/
theorem harishChandraParameterExistence : HarishChandraParameterExistenceStatement.{u} :=
  harishChandraParameterExistenceReduction
    Langlands.Algebra.HarishChandra.harishChandraIsomorphism

end Langlands.RealReductive
