import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement

/-! # Finiteness of rational nilpotent orbits in split types B and C -/

namespace Langlands.Endoscopy.SplitBC

/-- All nilpotent adjoint orbits form a finite set, including the zero orbit. -/
def SplitNilFiniteStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (b : Family) (n : ℕ),
    letI := adjointAction b n F
    (Set.range (fun z : {z : lieSpace b n F // IsNilpotent z.val} =>
      MulAction.orbit (points b n F) z.val)).Finite

end Langlands.Endoscopy.SplitBC
