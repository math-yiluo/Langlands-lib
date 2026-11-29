import Langlands.BaseChange.CuspFormOrbitalVanishing
import Langlands.BaseChange.SupercuspidalEllipticPseudoCoefficientReduction

/-!
# Elliptic pseudo-coefficients of supercuspidal representations

The proof applies the reduction for supercuspidal pseudo-coefficients to the
vanishing theorem for orbital integrals of cusp forms.
-/

namespace Langlands.BaseChange

/-- An irreducible supercuspidal representation of `GL_n` has an elliptic
pseudo-coefficient that separates its trace from those of the other irreducible
admissible representations with the same central character. -/
theorem supercuspidalEllipticPseudoCoefficient.{u, uV, uW} :
    SupercuspidalEllipticPseudoCoefficientStatement.{u, uV, uW} :=
  supercuspidalEllipticPseudoCoefficientReduction.{u, uV, uW} cuspFormOrbitalVanishing.{u}

end Langlands.BaseChange
