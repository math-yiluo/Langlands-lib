import Langlands.Endoscopy.LocalDuality.NormalizerCocycleLift
import Langlands.Endoscopy.LocalDuality.NormalizerCocycleRealization

/-! # Reduction of the realization of elliptic Weyl twists to normalizer cocycles -/

namespace Langlands.Endoscopy.LocalDuality

universe u

/-- `NormalizerCocycleLiftStatement` and `NormalizerCocycleRealizationStatement` together
imply `WeylTwistRealizationStatement`. -/
def WeylTwistRealizationReductionStatement : Prop :=
  NormalizerCocycleLiftStatement.{u} → NormalizerCocycleRealizationStatement.{u} →
    WeylTwistRealizationStatement.{u}

end Langlands.Endoscopy.LocalDuality
