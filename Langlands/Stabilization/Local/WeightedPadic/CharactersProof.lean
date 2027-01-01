import Langlands.Stabilization.Local.WeightedPadic.CharacterReductionProof
import Langlands.Stabilization.Local.WeightedPadic.SemisimpleSpecializationProof
import Langlands.Stabilization.Local.WeightedPadic.AdmissibleLocalDensityProof

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion

universe u

/-- A twisted tempered trace has a density covariant at every regular point. -/
theorem characters : Characters.{u} :=
  characterReduction.{u} semisimpleSpecialization admissibleLocalDensity

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
