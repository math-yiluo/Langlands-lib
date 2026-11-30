import Langlands.BushnellKutzko.ZeroDepthNonCuspidalStepReduction
import Langlands.BushnellKutzko.NestedBetaExtensionInductionProof

/-!
# The noncuspidal depth-zero simple-character step (BK93 (8.1.5) and (8.1.6))

This file proves `ZeroDepthNonCuspidalStepStatement` (`zeroDepthNonCuspidalStep`). The module
`ZeroDepthNonCuspidalStepReduction` derives it from `NestedBetaExtensionInductionStatement`
(BK93 (5.2.5) for nested orders), and the module `NestedBetaExtensionInductionProof` proves that
statement.
-/

namespace Langlands.BushnellKutzko

universe uF uπ

/-- **BK93 (8.1.5), noncuspidal case, with Lemma (8.1.6).** Let `S = [𝔄, n, 0, β]` be a simple
stratum with `S.r = 0`, `θ ∈ C(𝔄, 0, β)`, `κ` a `β`-extension of a Heisenberg representation
over `θ`, and `ξ` a representation of `J(β, 𝔄)` trivial on `J¹(β, 𝔄)` whose restriction to
`U(𝔅)` is inflated from an external tensor product of irreducible representations of the
`GL(m_i, k_E)`, one of them noncuspidal. If a smooth representation `π` of `GL_n(F)` admits a
nonzero `J(β, 𝔄)`-intertwining map from `κ ⊗ ξ`, then `π` contains a simple character of a
stratum `T` with `T.r = 0` whose lattice chain has strictly larger period than that of `S`. -/
theorem zeroDepthNonCuspidalStep : ZeroDepthNonCuspidalStepStatement.{uF, uπ} :=
  zeroDepthNonCuspidalStepReduction nestedBetaExtensionInduction

end Langlands.BushnellKutzko
