import Langlands.Endoscopy.TransferFactor.ChoiceExistenceStatement
import Langlands.Endoscopy.TransferFactor.ChoicePointNormalization
import Langlands.Endoscopy.TransferFactor.WeilChoiceCentralizerProof

/-! # Reusing a Weil transfer factor choice at a rational conjugate -/

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- The same choice is admissible at every rational point geometrically conjugate
to its strongly regular image. -/
theorem quasiSplitChoiceConjugate : QuasiSplitChoiceConjugateStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
    hd γH c hreg hc γG x hx
  have hcent := Weil.choiceCentralizerLeTorus F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH
    s₀ sH hd γH c.imageInG c hreg hc
  exact IsQuasiSplitChoice.of_conj D q a₀ dsc dG dH ℓ pair art jH s₀ sH hc hcent x hx

end Langlands.Endoscopy.TransferFactor.Weil
