import Langlands.Endoscopy.LocalDuality.NormalizerCocycleRealization
import Langlands.GroupScheme.AlgebraicFundamentalGroupPreimageCentralizer

/-! # Reduction of the realization of normalizer cocycles to the preimage torus centralizer -/

namespace Langlands.Endoscopy.LocalDuality

universe u

/-- `PreimageTorusCentralizerStatement` implies `NormalizerCocycleRealizationStatement`. -/
def NormalizerCocycleRealizationReductionStatement : Prop :=
  GroupScheme.AlgebraicFundamentalGroup.PreimageTorusCentralizerStatement.{u} →
    NormalizerCocycleRealizationStatement.{u}

end Langlands.Endoscopy.LocalDuality
