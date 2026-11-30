import Langlands.Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement
import Langlands.Correspondence.HenniartCandidateExistenceExactStabilizerReductionStatement
import Langlands.Correspondence.HenniartCandidatePairBaseChangeStatement
import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferStatement

/-!
# Global inputs for compatible pairs of finite-image candidates

A conditional statement: seven named global inputs imply
`CertifiedCandidatePairCompatibilityStatement`, the existence, for every weak
cyclic base change certified by σ-lifts and every pair of finite quotients of
the two absolute Galois groups, of a pair of Henniart candidates compatible
with the base change on the classes factoring through the lower quotient.

The inputs are the exact-stabilizer form of Harris (1998), Proposition 4.8; the
totally complex forms of Henniart (2000), Théorème 2.4, of Corollaire 2.4 with
Lemme 2.8, and of the composite map of 3.8; uniqueness of σ-lifts
(Henniart–Lemaire 2011, II.2.9, Remarque (2)); the support form of the strong
cyclic lifting theorem (Arthur–Clozel 1989, Chapter III, Theorem 5.1); and the
monomial cyclic transfer `Global.HenniartMonomialCyclicTransferStatement`.
The implication is the relative version of the construction of candidates in
Henniart (2000), §§3.3–3.8 and 4.1; it is not a statement of that paper.
Proposition definition only.
-/

set_option autoImplicit false

universe uK uW uV uP

namespace Langlands.Henniart

open Global Global.PoleComparison ClassFieldTheory.Global.RelativeWeilGroup

/-- The seven named global inputs imply `CertifiedCandidatePairCompatibilityStatement`:
for every weak cyclic base change `Ch` of a prime cyclic step `M/L` certified by
σ-lifts for every `σ ≠ 1`, and every pair of finite quotients of the absolute Galois
groups of `L` and `M`, there are candidates `Φ_L` and `Φ_M` at these quotients with
`Ch ∘ Φ_L = Φ_M ∘ Res` on the classes factoring through the quotient of `L`.

The universes are those of the local fields (`uK`), of the Weil representation
carriers (`uW`), of the local automorphic carriers (`uV`) and of the global
presentations (`uP`); the number fields of the inputs are in universe `0`. -/
def CertifiedCandidatePairGlobalizationTCStatement : Prop :=
  Harris.Proposition48ExactStabilizerStatement.{uK, 0, 0, 0, uP} →
  AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP} →
  RelativeCertifiedPoleComparisonsTCStatement.{0, uW, uP} →
  HenniartCompositeMapTCStatement.{0, uK, uW, uP, uW} →
  BaseChange.SigmaLiftUniquenessStatement.{uK, uK, uV, max uK uV, max uK uV} →
  Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, 0, 0, uP, uP} →
  HenniartMonomialCyclicTransferStatement.{uW, uP} →
  CertifiedCandidatePairCompatibilityStatement.{uK, uW, uV}

end Langlands.Henniart
