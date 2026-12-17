import Langlands.Cohomology.Tate.FreeTensorCupProof
import Langlands.Cohomology.Tate.NormZeroCocycleProof
import Langlands.Endoscopy.LocalDuality.ComponentsProof
import Langlands.Endoscopy.LocalDuality.ExponentialCupProof
import Langlands.Endoscopy.LocalDuality.FiniteTensorProof
import Langlands.Endoscopy.LocalDuality.FiniteTorusProof
import Langlands.Endoscopy.LocalDuality.SplittingProof
import Langlands.Endoscopy.LocalDuality.TorusCupDescent
import Langlands.Endoscopy.LocalDuality.TorusDualityReductionProof
import Langlands.GaloisCohomology.Local.FiniteInvariantProof
import Langlands.GaloisCohomology.Local.TateClassProof

/-! # Local Tate–Nakayama duality for tori -/

namespace Langlands.Endoscopy.LocalDuality

open GaloisCohomology.Local Tate

universe u

/-- The canonical local class map and duality for tori, functorial in the torus. -/
theorem torusDuality : TorusDualityStatement.{u} :=
  torusDualityReduction
    (finiteTorusDuality freeTensorCup normZeroCocycle finiteTensor finiteInvariantStatement
      localTateClass exponentialCup torusSplitting)
    torusCupDescent componentDuality

end Langlands.Endoscopy.LocalDuality
