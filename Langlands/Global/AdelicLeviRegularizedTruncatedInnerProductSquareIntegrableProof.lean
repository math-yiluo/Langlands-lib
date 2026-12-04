import Langlands.Global.AdelicLeviRegularizedTruncatedInnerProductSquareIntegrableReduction
import Langlands.Global.AdelicLeviTwistedPairingSquareIntegrableValueProof
import Langlands.Global.AdelicRegularizedTruncatedInnerProductPolyExpProof

/-! # The regularized Levi integral of square-integrable inducing forms at zero -/

namespace Langlands.Global

/-- **Lapid 2011, §5.2, p. 320.** There is a threshold `c₀`, depending only on the fixed data
of the group and `K`, with the following property. Let `Q` be a standard parabolic subgroup, `μ_M`
any Haar measure on `M_Q(𝔸)`, `β` any continuous compactly supported weight on the coordinates
of `𝔞_Q` (no normalization of `∫ β`), `φ`, `ψ ∈ A^2_Q`, `λ`, `λ'` arbitrary complex parameters
and `T` with `c₀ < α(T)` for every simple relative root `α`. Then the weighted induced inner
product `(φ, ψ)_Q`, with the same `μ_M` and `β`, is a value at `ω = 0` of the meromorphic
continuation of the weighted Levi integral `∫_K I^{M_Q}(φ_λ(· k), ψ_{λ'}(· k), T, ω) dk` of the
twisted forms, with the `A_Q`-central exponents `λ + ρ_Q`, `λ' + ρ_Q`. The continuation comes
from Lemma 5 (2), and convergence and the value near zero come from the square-integrable
estimates on the Levi quotient. -/
theorem leviRegularizedTruncatedInnerProductSquareIntegrable :
    LeviRegularizedTruncatedInnerProductSquareIntegrableStatement :=
  leviRegularizedTruncatedInnerProductSquareIntegrable_of_value
    regularizedTruncatedInnerProductPolyExp
    ArthurTruncation.leviTwistedTruncatedInnerProductSquareIntegrableConvergence
    ArthurTruncation.leviTwistedTruncatedInnerProductSquareIntegrableValue

end Langlands.Global
