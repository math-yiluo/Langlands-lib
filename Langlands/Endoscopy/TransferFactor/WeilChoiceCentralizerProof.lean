import Langlands.Endoscopy.TransferFactor.WeilRelativeSteps
import Langlands.Endoscopy.TransferFactor.ChoiceCentralizerProof

/-! # Centralizers of the images of admissible choices, Weil-type group (proof)

This module proves `Weil.ChoiceCentralizerLeTorusStatement` (module
`Langlands.Endoscopy.TransferFactor.WeilRelativeSteps`): for the data of
`Weil.IsQuasiSplitTransferData`, a strongly regular `γ_G` and admissible choices `c` for
`(γ_H, γ_G)`, the centralizer of `γ_T = c.image` in `G(K)` lies in `T(K)`. The argument is the one
of `choiceCentralizerLeTorus` (module `Langlands.Endoscopy.TransferFactor.ChoiceCentralizerProof`),
through the Library lemma `centralizer_le_torusPoints_of_conj` proved there.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Proof of `Weil.ChoiceCentralizerLeTorusStatement`. -/
theorem choiceCentralizerLeTorus : Weil.ChoiceCentralizerLeTorusStatement.{u} := by
  intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH hdata
    γH γG c hreg hc
  obtain ⟨T'', i'', hi'', hcent⟩ := hreg
  obtain ⟨v, cls, κ, ⟨z, hz, ⟨h, hh, -⟩, -⟩, -, -⟩ := hc.deltaIIIOne
  have : Smooth G.X.hom := hdata.reductive.smooth
  exact centralizer_le_torusPoints_of_conj c.inclusion c.isMaximal i'' hi'' _ _ _ hcent hh

end Langlands.Endoscopy.TransferFactor.Weil
