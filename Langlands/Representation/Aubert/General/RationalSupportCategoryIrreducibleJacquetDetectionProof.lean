import Langlands.Representation.Aubert.General.RationalIrreducibleJacquetFactorDetection
import Langlands.Representation.Aubert.General.RationalCuspidalJacquetFactorProof

/-! # Irreducible Jacquet detection on the actual rational-point support categories -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- Proof of Renard, Théorème VI.5.4, on the actual standard rational-point
families: every irreducible member of the actual support category `Alg({I})`
has a nonzero actual normalized Jacquet module `r_J π` along a standard Levi
`M_J` associated with `M_I` by one rational point `n`, which satisfies the root
association and conjugates `M_J` onto `M_I`. The conditional detection theorem
is applied to the proved cuspidal Jacquet-factor extraction. -/
theorem rationalSupportCategoryIrreducibleJacquetDetection :
    RationalSupportCategoryIrreducibleJacquetDetectionStatement.{u, v} :=
  rationalSupportCategoryIrreducibleJacquetDetection_of_cuspidalFactors
    rationalCuspidalJacquetFactorExtraction

end Langlands.Aubert.General.RationalPointFamily
