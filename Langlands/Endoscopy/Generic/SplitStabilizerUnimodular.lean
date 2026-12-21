import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement

/-! # Unimodular stabilizers in split types B and C -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open SplitBC MulAction MeasureTheory

/-- The stabilizer of every element of the pinned split Lie algebra
under the adjoint action has right invariant Haar measure. -/
def SplitStabilizerUnimodularStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (b : Family) (n : ℕ),
    let G := points b n F
    letI := adjointAction b n F
    ∀ [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (x : lieSpace b n F),
      let H := stabilizer G x
      ∀ [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
        (dh : Measure H) [dh.IsHaarMeasure], dh.IsMulRightInvariant

end Langlands.Endoscopy.Generic
