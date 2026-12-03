import Langlands.Correspondence.HenniartCandidateExistenceTCReductionStatement
import Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement

/-! # Candidate existence from the spaced exact-stabilizer form of Proposition 4.8 -/

namespace Langlands.Henniart

universe uK uW uP uE uQ

/-- Candidate existence from spaced Harris induction, associated supercuspidal induction,
local relative class formation, certified pole comparisons and the composite-map properties. -/
def CandidateExistenceExactStabilizerSpacedReductionStatement : Prop :=
  Global.Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP} →
  ClassFieldTheory.Global.RelativeWeilGroup.AssociatedSupercuspidalInductionStatement.{0, uW, uP, uP} →
  ClassFieldTheory.Local.LocalRelativeClassFormationStatement.{0} →
  Global.PoleComparison.RelativeCertifiedPoleComparisonsStatement.{0, uW, uP} →
  Global.PoleComparison.HenniartCompositeMapStatement.{0, uK, uW, uP, uE} →
  CandidateExistenceStatement.{uK, uW, 0, uE, uQ}

/-- Candidate existence with the same spaced Harris hypothesis, using supercuspidal
induction, pole comparisons and composite-map properties over totally complex bases. -/
def CandidateExistenceExactStabilizerSpacedTCReductionWithLocalClassFormationStatement : Prop :=
  Global.Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP} →
  ClassFieldTheory.Global.RelativeWeilGroup.AssociatedSupercuspidalInductionTCStatement.{0, uW, uP, uP} →
  ClassFieldTheory.Local.LocalRelativeClassFormationStatement.{0} →
  Global.PoleComparison.RelativeCertifiedPoleComparisonsTCStatement.{0, uW, uP} →
  Global.PoleComparison.HenniartCompositeMapTCStatement.{0, uK, uW, uP, uE} →
  CandidateExistenceStatement.{uK, uW, 0, uE, uQ}

end Langlands.Henniart
