import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalWingTemperedProductReduction
import Langlands.Endoscopy.GenericIntertwining.EvenLeviScalarProof
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalArthurCorrectionProductProof

/-! # AGIKMS Proposition 1.7.2 for split `SO_{2m+2}` at tempered Levi parameters (flags with a wing)

Apply `evenOrthogonalWingTemperedProduct_of_inputs` to `evenLeviScalar` and
`evenOrthogonalArthurCorrectionProduct`.
-/

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w y uP uA z

/-- AGIKMS v3, Proposition 1.7.2, for Arthur's normalized operators on split `SO_{2m+2}` at the
flags `⟨c₀, some a⟩` with a wing, normalized by a tempered Levi parameter, given the
multiplicativity of Arthur's operators on the parabolics with Levi `M₁`. -/
theorem evenOrthogonalWingTemperedProduct :
    EvenOrthogonalWingTemperedProductStatement.{u,v,w,y,uP,uA,z} :=
  evenOrthogonalWingTemperedProduct_of_inputs evenLeviScalar evenOrthogonalArthurCorrectionProduct

end Langlands.Endoscopy.GenericIntertwining
