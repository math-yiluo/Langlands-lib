import Langlands.Endoscopy.Generic.EvenOrbit

/-! # Topology of the even special orthogonal adjoint action -/

namespace Langlands.Endoscopy.Generic
open MeasureTheory EvenOrthogonal

/-- Topological and Haar measure properties for the determinant-one action. -/
def EvenActionStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) (d : Fˣ),
    let G := evenPoints m d
    letI := evenAdjoint m d
    LocallyCompactSpace G ∧ SecondCountableTopology G ∧ IsModuleTopology F (lieSpace m d) ∧
    ContinuousSMul G (lieSpace m d) ∧ SMulCommClass G F (lieSpace m d) ∧
    ∀ [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure],
      dg.IsMulRightInvariant

end Langlands.Endoscopy.Generic
