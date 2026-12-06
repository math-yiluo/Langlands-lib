import Langlands.Covering.CoveredBlockProductProof
import Langlands.Covering.BlockRestrictionTensorDescent
import Langlands.Covering.MetaplecticTensorRestrictionRationalInvariantProof
import Langlands.Covering.MetaplecticInducedFunctionsAutomorphicProof
import Langlands.Covering.GlobalMetaplecticTensorProductCuspidality

/-! # Takeda's properties of the global metaplectic tensor product -/

universe u v w

namespace Langlands.Covering.GenuineAutomorphic

/-- The conjunction of the five properties of the global metaplectic tensor product
(Takeda 2017, §3, (3.10), (3.13) and the block cuspidality in Proposition 3.14; Takeda 2016,
Proposition 5.2). -/
theorem globalMetaplecticTensorProduct : GlobalMetaplecticTensorProductStatement.{u, v, w} :=
  ⟨coveredBlockProduct_mul_surjective, blockRestrictionTensorDescent,
    metaplecticTensorRestrictionRationalInvariant, metaplecticInducedFunctionsAutomorphic,
    metaplecticInducedFunctionsCuspidal⟩

end Langlands.Covering.GenuineAutomorphic
