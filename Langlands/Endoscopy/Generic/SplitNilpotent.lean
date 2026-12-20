import Langlands.Endoscopy.Generic.OrbitScaling
import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement

/-! # Square scaling for every nilpotent in split types B and C -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open SplitBC

/-- The relative Haar character at any nilpotent for the pinned split
matrix model, with exponent the rank of its commutator. -/
def SplitNilpotentStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (b : Family) (n : ℕ),
    let G := points b n F
    letI := adjointAction b n F
    ∀ [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (x : lieSpace b n F), IsNilpotent x.val →
      OrbitModulus F G x (Module.finrank F (LinearMap.range
        ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp (lieSpace b n F).subtype)))

end Langlands.Endoscopy.Generic
