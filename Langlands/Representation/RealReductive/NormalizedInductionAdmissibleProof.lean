import Langlands.Representation.RealReductive.NormalizedInductionAdmissibleStatement
import Langlands.Representation.RealReductive.InductionCompactAdmissibility

/-! # Proof of admissibility of normalized induction from a finite-dimensional representation -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- **Normalized induction from a finite-dimensional representation is admissible**: the
statement `NormalizedInductionAdmissibleStatement` holds. It is
`ParabolicPair.isAdmissibleLC_normalizedInductionRep` of the module
`InductionCompactAdmissibility`. -/
theorem normalizedInductionAdmissible : NormalizedInductionAdmissibleStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P σ hσ ν
  have := hσ
  exact P.isAdmissibleLC_normalizedInductionRep σ ν

end Langlands.RealReductive
