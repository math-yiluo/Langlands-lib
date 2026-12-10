import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryIsomorphismReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedCocycleProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnitaryInversionHolomorphyProof

/-!
# Archimedean normalized operators at unitary parameters are isomorphisms

The theorem `unitaryIsomorphism` proves `UnitaryIsomorphismStatement`, Mœglin–Waldspurger
(1989), §I.1, property (3), for `GL_N(ℝ)` and `GL_N(ℂ)`. See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- Mœglin–Waldspurger (1989), §I.1 (3), over `ℝ` and `ℂ`: for unitarizable irreducible
admissible blocks and `Re(s_i - s_j) = 0` on the inversions of `σ`, the normalized operator
`N(σ, π, ·)` is holomorphic at `s` and each of its values there is bijective. -/
theorem unitaryIsomorphism : UnitaryIsomorphismStatement :=
  unitaryIsomorphismReduction normalizedCocycle unitaryInversionHolomorphy

end Langlands.NormalizedIntertwining.Archimedean
