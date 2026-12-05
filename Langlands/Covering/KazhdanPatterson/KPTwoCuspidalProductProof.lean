import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProductFromInputs
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductProof
import Langlands.Covering.KazhdanPatterson.KPTwoBlockCuspidalReducibilityProof
import Langlands.Covering.KazhdanPatterson.KPTwoBlockWeylConjugateProof
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductFactorsProof
import Langlands.Covering.KazhdanPatterson.KPTwoBlockSwapIrreducibilityProof
import Langlands.Covering.KazhdanPatterson.KPCuspidalSquareIrreducibilityProof
import Langlands.Covering.KazhdanPatterson.KPCuspidalReducibilityPointExistenceProof
import Langlands.Covering.KazhdanPatterson.KPPositiveReducibilityPointComparison
import Langlands.Covering.KazhdanPatterson.KPIntegerRatioIrreducibility

/-!
# Proof of the two-cuspidal product criterion for Kazhdan–Patterson covers

`kpTwoCuspidalProduct` proves `KPTwoCuspidalProductStatement` (Kaplan, Lapid and Zou,
Proposition 6.10). It applies the reduction `kpTwoCuspidalProduct_of_inputs` to the proved
metaplectic tensor product existence and uniqueness and to the proved forms of the seven input
propositions. The uniqueness of the positive reducibility point comes from the integer-ratio
case `kpIntegerRatioIrreducibility` through `kpCuspidalReducibilityPointUniqueness_of_integerRatio`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

universe u

/-- Kaplan–Lapid–Zou, Proposition 6.10: for irreducible quasicuspidal genuine representations of
Kazhdan–Patterson covers, products of two blocks of different sizes are irreducible, products of
two blocks of equal size are irreducible unless the factors lie on one real line up to weak
equivalence, and on the line of `ρ` there is a unique `s₀ > 0` such that the product of `ρ` and
`ρ ν^s` is reducible exactly at `s = ± s₀`. -/
theorem kpTwoCuspidalProduct : KPTwoCuspidalProductStatement.{u} :=
  kpTwoCuspidalProduct_of_inputs kpMetaplecticTensorProduct kpTwoBlockCuspidalReducibility
    kpTwoBlockWeylConjugate kpMetaplecticTensorProductFactors kpTwoBlockSwapIrreducibility
    kpCuspidalSquareIrreducibility kpCuspidalReducibilityPointExistence
    (kpCuspidalReducibilityPointUniqueness_of_integerRatio kpIntegerRatioIrreducibility)

end Langlands.KazhdanPatterson
