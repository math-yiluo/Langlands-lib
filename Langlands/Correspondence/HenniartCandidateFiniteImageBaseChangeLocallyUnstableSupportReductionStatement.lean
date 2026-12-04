import Langlands.Automorphic.Unramified.CyclicBaseChangeUnitarySupportComparisonStatement
import Langlands.Correspondence.HenniartCandidateFiniteImageBaseChangeSpacedReductionStatement
import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement

/-!
# Finite-image compatibility from seven global inputs, with unitary support comparison

A conditional statement: seven named global inputs imply
`CandidateFiniteImageBaseChangeCompatibilityReductionStatement`. Inputs 1–5 and 7 and the
conclusion are those of `CandidateFiniteImageBaseChangeLocallyUnstableReductionStatement`.
Its sixth input, the support form of the strong cyclic lifting theorem (Arthur–Clozel 1989,
Chapter III, Theorem 5.1), is replaced by
`Automorphic.IsobaricData.CyclicBaseChangeUnitarySupportComparisonStatement`: clause N′ of
that support form, in lattice form, for local supports that consist of unitary
supercuspidal classes. The implication is the relative version of the construction of
candidates in Henniart (2000), §§3.3–3.8 and 4.1, followed by the local evaluation of
stable images (§§4.1–4.4); it is not a statement of that paper. Proposition definition
only.
-/

set_option autoImplicit false

universe uK uW uV uP

namespace Langlands.Henniart

open Global Global.PoleComparison ClassFieldTheory.Global.RelativeWeilGroup

/-- The seven global inputs for finite-image compatibility, with the support comparison for
unitary supports in place of the strong support statement. The universes are those of the
local fields (`uK`), of the Weil representation carriers (`uW`), of the local automorphic
carriers (`uV`) and of the global presentations (`uP`); the number fields of the inputs are
in universe `0`. -/
def CandidateFiniteImageBaseChangeLocallyUnstableSupportReductionStatement : Prop :=
  Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP} →
  AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP} →
  RelativeCertifiedPoleComparisonsTCStatement.{0, uW, uP} →
  HenniartCompositeMapTCStatement.{0, uK, uW, uP, uW} →
  BaseChange.SigmaLiftUniquenessStatement.{uK, uK, uV, max uK uV, max uK uV} →
  Automorphic.IsobaricData.CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, 0, 0, uP, uP} →
  HenniartMonomialCyclicTransferExactStabilizerLocallyUnstableStatement.{uK, uW, uP} →
  CandidateFiniteImageBaseChangeCompatibilityReductionStatement.{uK, uW, uV}

end Langlands.Henniart
