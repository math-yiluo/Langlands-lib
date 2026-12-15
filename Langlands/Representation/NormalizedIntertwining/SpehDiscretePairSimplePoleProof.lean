import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairSimplePoleReduction
import Langlands.Representation.NormalizedIntertwining.DiscretePairPolesProof

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- The simple-pole bound in the induction step of Mœglin–Waldspurger, §I.6.2 (i). -/
theorem spehDiscretePairSimplePole : SpehDiscretePairSimplePoleStatement.{uF, uV} :=
  spehDiscretePairSimplePole_of_discretePairPole discretePairPoles

end Langlands.NormalizedIntertwining
