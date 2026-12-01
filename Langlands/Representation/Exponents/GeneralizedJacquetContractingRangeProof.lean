import Langlands.Representation.Exponents.GeneralizedJacquetContractingRangeOfStabilization
import Langlands.Representation.Exponents.UniformCompressionStabilization

/-! # Renard VI.9.1, Remark 3: compression by elements of `A^+(ε)`

This module proves `GeneralizedJacquetContractingRangeStatement` (Renard 2026, VI.9.1,
Remarque 3) for actual rational parabolics `P = MN` and `P̄ = MN̄`, at arbitrary independent
field and carrier universes. The proof applies `generalizedJacquetContractingRange_of_stabilization`
to the uniform stabilization theorem `uniformCompressionStabilization`.
-/

namespace Langlands.Aubert.General.RepresentedParabolic

universe u v

/-- Renard VI.9.1, Remark 3: there is `ε > 0` such that for every `t ∈ A^+(ε)` and every smooth
representation, the kernel and the range of the compressed action of `t` on `V^K` are the
kernel supremum `V^K_0` and the stable image `V^K_*` of a fixed `M`-central Iwahori
contraction `t₀`. This is `generalizedJacquetContractingRange_of_stabilization` applied to
the uniform stabilization Proposition `uniformCompressionStabilization`. -/
theorem generalizedJacquetContractingRange : GeneralizedJacquetContractingRangeStatement.{u, v} :=
  generalizedJacquetContractingRange_of_stabilization
    RationalPointFamily.uniformCompressionStabilization.{u, v}

end Langlands.Aubert.General.RepresentedParabolic
