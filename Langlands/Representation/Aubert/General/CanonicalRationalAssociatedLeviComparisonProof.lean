import Langlands.Representation.Aubert.General.CanonicalRationalAssociatedLeviComparisonReductionProof
import Langlands.Representation.Aubert.General.RationalCorrectedGradedVanishingProof

/-! # Proof of the canonical associated-Levi Jacquet comparison -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- Display (∗∗) of Aubert's 1996 erratum (printed p. 4690) for the canonical
actual rational-point families: on the full actual support category `Alg({I})`,
`r_I ∘ D̃_G ≅ Ad(n) ∘ D̃_{L_{I'}} ∘ r_{I'}` for every normalizer lift `n` of the
longest representative `w_I`, with `I' = w_I⁻¹(I)`. The published reduction to
corrected graded vanishing is applied to the proof of that vanishing. -/
theorem canonicalRationalAssociatedLeviComparison :
    CanonicalRationalAssociatedLeviComparisonStatement.{u, v} :=
  canonicalRationalAssociatedLeviComparisonReduction.{u, v}
    rationalCorrectedGradedVanishing.{u, v}

end Langlands.Aubert.General.RationalPointFamily
