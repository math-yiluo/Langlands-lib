import Langlands.BaseChange.CuspidalPseudoCoefficientExistenceReduction
import Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacterReduction
import Langlands.BaseChange.EllipticPseudoCoefficientOrbital
import Langlands.BaseChange.ProperInducedVanishingOrbital
import Langlands.BaseChange.TwistedTracePaleyWiener
import Langlands.JacquetLanglands.SquareIntegrableCharacterNearIdentityFromTransfer
import Langlands.JacquetLanglands.SquareIntegrableTransferProof

/-!
# Existence of elliptic pseudo-coefficients for the discrete series of `GL_n(F)`

`cuspidalPseudoCoefficientExistence` proves `CuspidalPseudoCoefficientExistenceStatement`:
every irreducible admissible square-integrable representation `π` of `GL_n(F)`, `0 < n`, over a
nonarchimedean local field of characteristic zero has a locally constant, compactly supported
pseudo-coefficient whose traces at the representations induced from proper standard parabolic
subgroups vanish, whose orbital integrals vanish off the elliptic set, and whose orbital
integrals are nonzero at the regular elliptic elements near `1` (Kazhdan 1986, Theorems J(b)
and K; Henniart–Lemaire 2011, II.5.13, II.5.14 and II.6.7).

The proof inserts five proved results into `cuspidalPseudoCoefficientExistenceReduction`:
the twisted trace Paley–Wiener theorem and the vanishing off the elliptic set of the orbital
integrals of test functions killing the properly induced characters (both at `E = F`), the
simple local trace formula for slice-normalized pseudo-coefficients (obtained from the one for
pseudo-coefficients by `determinantSliceEllipticOrbitalCharacter_reduction`), and the constancy
near `1` of the characters of square-integrable representations (obtained from the existence of
the Jacquet–Langlands transfer). See the paired Markdown.
-/

namespace Langlands.BaseChange

open Langlands.JacquetLanglands

universe u uV

/-- **Existence of elliptic pseudo-coefficients for the discrete series of `GL_n(F)`**
(Kazhdan 1986, Theorems J(b) and K; Henniart–Lemaire 2011, II.5.13, II.5.14 and II.6.7):
a pseudo-coefficient with vanishing properly induced traces, orbital integrals vanishing off the
elliptic set, and nonzero orbital integrals at the regular elliptic elements near `1`. -/
theorem cuspidalPseudoCoefficientExistence :
    CuspidalPseudoCoefficientExistenceStatement.{u, uV} :=
  cuspidalPseudoCoefficientExistenceReduction twistedTracePaleyWiener
    properInducedVanishingOrbital
    (determinantSliceEllipticOrbitalCharacter_reduction properInducedVanishingOrbital
      ellipticPseudoCoefficientOrbital)
    (squareIntegrableCharacterNearIdentityFromTransfer squareIntegrableTransferExistence)

end Langlands.BaseChange
