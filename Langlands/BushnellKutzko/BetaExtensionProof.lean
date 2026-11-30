import Langlands.BushnellKutzko.BetaExtensionExistenceAssembly
import Langlands.BushnellKutzko.MaximalOrderBetaExtensionProof
import Langlands.BushnellKutzko.SimpleCharacterTransferProof

/-! # Existence and classification of `β`-extensions -/

namespace Langlands.BushnellKutzko

universe uF uV uW uW₁ uW₂

/-- **BK93 (5.2.2)(i)–(ii).** Every Heisenberg representation over a simple character
at level zero admits a `β`-extension. Its `β`-extensions are the twists of any one of
them by characters trivial on `J¹` and given on the relative units by a residue
determinant character, in the sense of `BetaExtensionStatement`. -/
theorem betaExtension : BetaExtensionStatement.{uF, uV, uW, uW₁, uW₂} :=
  betaExtension_of_maximal_and_transfer maximalOrderBetaExtension simpleCharacterTransfer

end Langlands.BushnellKutzko
