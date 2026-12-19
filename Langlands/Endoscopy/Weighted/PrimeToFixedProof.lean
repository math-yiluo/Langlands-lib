import Langlands.Endoscopy.Weighted.PrimeToFixedReduction
import Langlands.GroupScheme.FiniteOrderFixedReductiveProof
import Langlands.GroupScheme.FiniteOrderFixedComponentProof

/-! # The connected fixed group of a prime-to-`p` finite-order automorphism: proof -/

universe u

namespace Langlands.Endoscopy.Weighted

/-- For a connected reductive group `G` over a `p`-adic field of characteristic zero and an
automorphism `α` with `α ^ m = 1`, `0 < m` and `p` coprime to `m`, a connected fixed group of
`α` exists, and every one is a closed connected reductive subgroup of `G` with closed rational
points, tangent space the `σ`-fixed vectors (`σ ^ m = 1`), and topologically unipotent
rational points exactly the topologically unipotent `α`-fixed points of `G(F)`. -/
theorem primeToFixed : PrimeToFixedStatement.{u} :=
  primeToFixed_of Langlands.GroupScheme.finiteOrderFixedReductive
    Langlands.GroupScheme.finiteOrderFixedComponent

end Langlands.Endoscopy.Weighted
