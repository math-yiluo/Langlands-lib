import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviComplexStandard

/-!
# Intertwiners to the reversed block induction

`reverseInducedKernel` proves `ReverseInducedKernelStatement` (module `ReverseInducedKernel`)
from its real case `realReverseInducedKernel` (module `LeviRealStandard`) and its complex case
`complexReverseInducedKernel` (module `LeviComplexStandard`). See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

set_option autoImplicit false

/-- **Intertwiners to the reversed block induction for `GL_N(ℝ)` and `GL_N(ℂ)`.** For
discrete-series blocks `δ_i` and `Re s_1 ≥ ⋯ ≥ Re s_r`, every `(𝔤, K)`-map from `I(δ, s)_K`
to the induction of the reversed blocks with reversed parameters vanishes on every proper
`(𝔤, K)`-submodule of `I(δ, s)_K`. -/
theorem reverseInducedKernel : ReverseInducedKernelStatement :=
  ⟨realReverseInducedKernel, complexReverseInducedKernel⟩

end Langlands.NormalizedIntertwining.Archimedean
