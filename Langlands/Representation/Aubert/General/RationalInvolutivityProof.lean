import Langlands.Representation.Aubert.General.RationalTermTransitivityProof
import Langlands.Representation.Aubert.General.RationalInducedWeylConjugacyProof

/-! # Involutivity of the alternating operator on actual rational points -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- Aubert Theorem 1.7(3) for the actual standard family of `RationalPoint k G.X`:
the alternating operator `D = ∑_I (-1)^|I| i_I ∘ r_I` satisfies
`D.comp D = LinearMap.id` on the whole exact finite-length Grothendieck group. -/
theorem rationalInvolutivity : RationalInvolutivityStatement.{u, v} :=
  rationalInvolutivityStatement_of_inducedK0WeylConjugacy.{u, v}
    rationalInducedK0WeylConjugacy.{u, v}

end Langlands.Aubert.General.RationalPointFamily
