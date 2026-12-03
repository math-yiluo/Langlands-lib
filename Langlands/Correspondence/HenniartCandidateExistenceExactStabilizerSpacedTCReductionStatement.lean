import Langlands.Correspondence.HenniartCandidateExistenceTCReductionStatement
import Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement

/-!
# Candidate existence from the spaced exact-stabilizer inputs

This proposition packages Henniart's single-field construction using the
exact-stabilizer form of Harris's Proposition 4.8 over CM data with even real
degree and spaced infinity weights. The induction, pole comparison and
composite-map hypotheses are over totally complex number fields.
-/

set_option autoImplicit false

namespace Langlands.Henniart

universe uK uW uP uE uQ

open Global Global.PoleComparison ClassFieldTheory.Global.RelativeWeilGroup

/-- The spaced exact-stabilizer form of Harris's Proposition 4.8 and the totally
complex forms of the supercuspidal induction, certified pole comparisons and
composite-map properties imply Henniart's candidate existence at every finite
Galois quotient, with automorphic lattice universe `0`. -/
def CandidateExistenceExactStabilizerSpacedTCReductionStatement : Prop :=
  Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP} →
  AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP} →
  RelativeCertifiedPoleComparisonsTCStatement.{0, uW, uP} →
  HenniartCompositeMapTCStatement.{0, uK, uW, uP, uE} →
  CandidateExistenceStatement.{uK, uW, 0, uE, uQ}

end Langlands.Henniart
