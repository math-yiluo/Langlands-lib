import Langlands.BushnellKutzko.ZeroDepthCharacterStepReduction
import Langlands.BushnellKutzko.BetaExtensionProof
import Langlands.BushnellKutzko.ZeroDepthNonCuspidalStepProof

/-!
# The depth-zero simple-character step of BK93 (8.1.5)

This file proves `ZeroDepthCharacterStepStatement` (`zeroDepthCharacterStep`). The module
`ZeroDepthCharacterStepReduction` derives it from `BetaExtensionStatement` (BK93 (5.2.2)) and
`ZeroDepthNonCuspidalStepStatement` (BK93 p. 269 with Lemma (8.1.6)). The modules
`BetaExtensionProof` and `ZeroDepthNonCuspidalStepProof` prove these two statements.
-/

namespace Langlands.BushnellKutzko

universe uF uπ uρ

/-- **BK93 (8.1.5), simple characters of depth zero (printed pp. 268–270).** An irreducible
smooth representation of `GL_N(F)` containing a simple character `θ ∈ C(𝔄, 0, β)` of a simple
stratum `[𝔄, n, 0, β]` contains a simple type or a split type of level `(x, 0)`. -/
theorem zeroDepthCharacterStep : ZeroDepthCharacterStepStatement.{uF, uπ, uρ} :=
  zeroDepthCharacterStepReduction.{uF, uπ, uρ} betaExtension.{uF, uF, 0, 0, 0}
    zeroDepthNonCuspidalStep.{uF, uπ}

end Langlands.BushnellKutzko
