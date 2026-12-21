import Langlands.Endoscopy.Generic.UnitaryOrbit

/-! # Rational nilpotent orbits for the quasi-split unitary group -/

namespace Langlands.Endoscopy.UnitaryRegular
open Generic QuasiSplitUnitary

/-- The nilpotent cone is a finite union of rational adjoint orbits. -/
def UnitaryNilFiniteStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
    letI := unitaryAdjoint a n
    (Set.range (fun z : {z : lieSpace a n // IsNilpotent z.val} =>
      MulAction.orbit (groupOf (conjugation a) n) z.val)).Finite

end Langlands.Endoscopy.UnitaryRegular
