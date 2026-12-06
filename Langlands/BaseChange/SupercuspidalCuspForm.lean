import Langlands.BaseChange.SupercuspidalCuspFormReduction
import Langlands.BaseChange.SupercuspidalCoefficientEllipticOrbital
import Langlands.JacquetLanglands.EllipticCharacterNearOneFromTransfer
import Langlands.JacquetLanglands.SquareIntegrableTransferProof

/-!
# Supercuspidal cusp-form pseudo-coefficients with nonzero elliptic orbital integrals

`supercuspidalCuspForm` proves `SupercuspidalCuspFormStatement`. See the paired Markdown.
-/

namespace Langlands.BaseChange

universe u uV

/-- Every irreducible supercuspidal representation of `GL_n(F)` has a cusp-form
pseudo-coefficient whose orbital integrals at the regular elliptic elements near `1` are
nonzero. -/
theorem supercuspidalCuspForm : SupercuspidalCuspFormStatement.{u, uV} :=
  supercuspidalCuspFormReduction supercuspidalCoefficientEllipticOrbital.{u, u, uV}
    (JacquetLanglands.ellipticCharacterNearOneFromTransfer
      JacquetLanglands.squareIntegrableTransferExistence.{u, uV, 0})

end Langlands.BaseChange
