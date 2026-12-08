import Langlands.BaseChange.CuspidalPseudoCoefficientExistence
import Langlands.BaseChange.DeterminantSliceEllipticNonvanishingReduction
import Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacter
import Langlands.BaseChange.DeterminantSlicePseudoCoefficientReduction
import Langlands.JacquetLanglands.SquareIntegrableCharacterNearIdentityFromTransfer
import Langlands.JacquetLanglands.SquareIntegrableTransferProof

/-!
# Existence of pseudo-coefficients normalized on determinant slices

`determinantSlicePseudoCoefficientExistence` proves
`DeterminantSlicePseudoCoefficientExistenceStatement`: every irreducible admissible
square-integrable representation `π` of `GL_n(F)`, `0 < n`, over a nonarchimedean local field
of characteristic zero has a locally constant, compactly supported pseudo-coefficient whose
characters at the representations induced from proper standard parabolic subgroups vanish,
which is normalized on determinant slices, and whose orbital integrals are nonzero at the
regular elliptic elements near `1`. Henniart–Lemaire (2011, II.5.13 and II.5.14) construct
pseudo-coefficients with fixed central character and vanishing characters at the proper
inductions, and their II.6.7 gives the elliptic nonvanishing argument in the setting of nonzero
characteristic of their II.6.1. Kazhdan's Theorem K (1986) is the analogue for groups with
compact centre.

The proof inserts three proved results into two implications:

* `determinantSlicePseudoCoefficientReduction` derives the statement from
  `CuspidalPseudoCoefficientExistenceStatement` and
  `DeterminantSliceEllipticNonvanishingStatement`;
* `determinantSliceEllipticNonvanishing_reduction` derives
  `DeterminantSliceEllipticNonvanishingStatement` from
  `DeterminantSliceEllipticOrbitalCharacterStatement` and
  `JacquetLanglands.SquareIntegrableCharacterNearIdentityStatement`;
* the inputs are `cuspidalPseudoCoefficientExistence`,
  `determinantSliceEllipticOrbitalCharacter`, and the fact that the character of a discrete
  series representation is a nonzero constant on the regular elliptic elements of a
  neighbourhood of `1`, obtained by `squareIntegrableCharacterNearIdentityFromTransfer` from the
  characteristic-zero Jacquet–Langlands transfer `squareIntegrableTransferExistence`.

See the paired Markdown.
-/

namespace Langlands.BaseChange

open Langlands.JacquetLanglands

universe u uV

/-- **Existence of pseudo-coefficients normalized on determinant slices**
(compare Henniart–Lemaire 2011, II.5.13, II.5.14 and II.6.7, and, for groups with compact
centre, Kazhdan 1986, Theorem K): a pseudo-coefficient of a discrete series representation of `GL_n(F)` with vanishing characters
at the proper inductions, normalized on determinant slices, and with nonzero orbital integrals
at the regular elliptic elements near `1`. -/
theorem determinantSlicePseudoCoefficientExistence :
    DeterminantSlicePseudoCoefficientExistenceStatement.{u, uV} :=
  determinantSlicePseudoCoefficientReduction cuspidalPseudoCoefficientExistence
    (determinantSliceEllipticNonvanishing_reduction determinantSliceEllipticOrbitalCharacter
      (squareIntegrableCharacterNearIdentityFromTransfer squareIntegrableTransferExistence))

end Langlands.BaseChange
