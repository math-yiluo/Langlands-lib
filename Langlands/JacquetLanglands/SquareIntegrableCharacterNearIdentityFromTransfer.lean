import Langlands.JacquetLanglands.EllipticCharacterNearOneFromTransfer
import Langlands.JacquetLanglands.SquareIntegrableCharacterNearIdentityStatement

/-!
# Character constancy near the identity for square-integrable representations, from transfer

`SquareIntegrableCharacterNearIdentityStatement` is the restriction of
`EllipticCharacterNearOneStatement` to positive rank and to representations that are
square-integrable modulo the centre. The theorem
`squareIntegrableCharacterNearIdentity_of_ellipticCharacterNearOne` proves this implication, and
`squareIntegrableCharacterNearIdentityFromTransfer` composes it with
`ellipticCharacterNearOneFromTransfer`, whose premise is the existence of the
Jacquet–Langlands transfer of square-integrable representations
(`SquareIntegrableTransferExistenceStatement`). See the paired Markdown.
-/

namespace Langlands.JacquetLanglands

universe u uV

/-- `EllipticCharacterNearOneStatement` implies `SquareIntegrableCharacterNearIdentityStatement`:
a representation that is square-integrable modulo the centre is essentially square-integrable,
and the hypothesis `0 < n` is dropped. -/
theorem squareIntegrableCharacterNearIdentity_of_ellipticCharacterNearOne
    (h : EllipticCharacterNearOneStatement.{u, uV}) :
    SquareIntegrableCharacterNearIdentityStatement.{u, uV} := by
  intro F _ _ _ _ _ n _ V _ _ π hπ hirr hsq
  exact h F n V π hπ hirr hsq.isEssentiallySquareIntegrable

/-- The existence of the Jacquet–Langlands transfer of square-integrable representations, with
division-side carriers in `Type 0`, implies that the character of an irreducible
square-integrable representation of `GL_n(F)` is a nonzero constant on the regular elliptic
elements near `1` (Henniart–Lemaire 2011, II.6.7). -/
def SquareIntegrableCharacterNearIdentityFromTransferStatement : Prop :=
  SquareIntegrableTransferExistenceStatement.{u, uV, 0} →
    SquareIntegrableCharacterNearIdentityStatement.{u, uV}

/-- Proof of `SquareIntegrableCharacterNearIdentityFromTransferStatement`, by
`ellipticCharacterNearOneFromTransfer` and
`squareIntegrableCharacterNearIdentity_of_ellipticCharacterNearOne`. -/
theorem squareIntegrableCharacterNearIdentityFromTransfer :
    SquareIntegrableCharacterNearIdentityFromTransferStatement.{u, uV} :=
  fun hT =>
    squareIntegrableCharacterNearIdentity_of_ellipticCharacterNearOne
      (ellipticCharacterNearOneFromTransfer hT)

end Langlands.JacquetLanglands
