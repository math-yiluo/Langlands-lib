import Langlands.Representation.RealReductive.Bridge.ClozelComplexTestStatement
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.EulerPoincareOrbitalStatement

/-! # The real-place pair for the noncompact unitary signature -/

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura.ClozelRealPlace

set_option autoImplicit false

/-- The shared complex test and the untwisted Euler–Poincaré orbital identity
suffice for the pair at signature `(n−1,1)`. -/
def ClozelNoncompactPairReductionStatement : Prop :=
  ∀ n : ℕ, ClozelComplexTestStatement n →
    EulerPoincareOrbitalStatement.{0,0,0,0} (clozelNoncompactUnitary n) →
    NoncompactPlacePair n

end Langlands.RealReductive.Bridge
