import Langlands.Endoscopy.Generic.EvenOrbit

/-! # Finiteness of rational nilpotent orbits for even special orthogonal groups -/

namespace Langlands.Endoscopy.EvenOrthogonal
open Generic

/-- Finiteness under determinant-one isometries for every discriminant parameter. -/
def EvenNilFiniteStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (m : ℕ) (d : Fˣ),
    letI := evenAdjoint m d
    (Set.range (fun z : {z : lieSpace m d // IsNilpotent z.val} =>
      MulAction.orbit (evenPoints m d) z.val)).Finite

end Langlands.Endoscopy.EvenOrthogonal
