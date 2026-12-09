import Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImageReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.ReverseInducedKernelProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedHolomorphyProof

/-!
# The Langlands quotient as image of the longest normalized operator (MW §I.2 (1))

`langlandsQuotientImage` proves `LanglandsQuotientImageStatement` (module
`LanglandsQuotientImage`) for `GL_N(ℝ)` and `GL_N(ℂ)` by applying the reduction
`langlandsQuotientImageReduction` to MW §I.1 (2) for tempered blocks and to the kernel property
`reverseInducedKernel` of maps to the reversed block induction. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

set_option autoImplicit false

/-- **MW 1989, §I.2 (1), for `GL_N(ℝ)` and `GL_N(ℂ)`.** For irreducible admissible discrete
series blocks `δ_i` and `Re s_1 ≥ ⋯ ≥ Re s_r`, the normalized operator `N(w, δ, ·)` of the longest
permutation `w` is holomorphic at `s`, and the kernel of each of its values is the unique maximal
proper `(𝔤, K)`-submodule of `I(δ, s)`. -/
theorem langlandsQuotientImage : LanglandsQuotientImageStatement :=
  langlandsQuotientImageReduction temperedHolomorphy reverseInducedKernel

end Langlands.NormalizedIntertwining.Archimedean
