import Langlands.Endoscopy.Generic.UnitaryOrbit

/-! # Topology of the unitary adjoint action -/

namespace Langlands.Endoscopy.Generic
open MeasureTheory UnitaryRegular QuasiSplitUnitary Tempered.TraceCartan

/-- The unitary group and Lie algebra use the spectral extension topology. -/
def UnitaryActionStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    let G := groupOf (conjugation a) n
    letI := unitaryAdjoint a n
    LocallyCompactSpace G ∧ SecondCountableTopology G ∧ IsModuleTopology F (lieSpace a n) ∧
    ContinuousSMul G (lieSpace a n) ∧ SMulCommClass G F (lieSpace a n) ∧
    ∀ [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure],
      dg.IsMulRightInvariant

end Langlands.Endoscopy.Generic
