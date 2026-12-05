import Langlands.BaseChange.CyclicInductionKappaLiftUniqueStatement
import Langlands.BaseChange.KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement

/-! # Reduction of κ-lift uniqueness to local integrability -/

set_option autoImplicit false

namespace Langlands.BaseChange

universe u v uV uV' uW

/-- Local integrability and regular local constancy for the two κ-twisted characters imply
the uniqueness of κ-lifts in Henniart–Herb 3.11, Corollary. -/
def CyclicInductionKappaLiftUniqueReductionStatement : Prop :=
  KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement.{u, uV} →
  KappaTwistedCharacterPositiveRankLocalIntegrabilityStatement.{u, uV'} →
  CyclicInductionKappaLiftUniqueStatement.{u, v, uV, uV', uW}

end Langlands.BaseChange
