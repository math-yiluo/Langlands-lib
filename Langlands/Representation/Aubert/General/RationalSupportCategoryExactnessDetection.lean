import Langlands.Representation.Aubert.General.RationalSupportCategoryExactnessReduction
import Langlands.Representation.Aubert.General.RationalSupportCategoryZeroDetection

/-! # Exactness detection on the actual rational-point support categories: proof -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- Aubert's erratum (1996, p. 4687), first sentence of the corrected proof, on
the actual standard rational-point families: for actual equivariant maps
`f : A ⟶ B` and `g : B ⟶ C` of smooth representations with `B` in the actual
support category `Alg({I})`, the pair is exact exactly when its images under all
actual normalized Jacquet functors along the standard Levis associated to `I`
are exact. The conditional reduction to zero detection is applied to the proved
zero-detection theorem. -/
theorem rationalSupportCategoryExactnessDetection :
    RationalSupportCategoryExactnessDetectionStatement.{u, v} :=
  rationalSupportCategoryExactnessDetection_of_zeroDetection
    rationalSupportCategoryZeroDetection

end Langlands.Aubert.General.RationalPointFamily
