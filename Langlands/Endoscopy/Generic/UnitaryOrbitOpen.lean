import Langlands.Endoscopy.Generic.UnitaryOrbit

/-! # The nilpotent fiber of the unitary adjoint action -/

namespace Langlands.Endoscopy.Generic
open MulAction UnitaryRegular QuasiSplitUnitary Tempered.TraceCartan

/-- Regular nilpotent orbits are open in the invariant fiber through zero. -/
def UnitaryOrbitOpenStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    let G := groupOf (conjugation a) (n+1)
    letI : SMul G (lieSpace a (n+1)) := (unitaryAdjoint a (n+1)).toSMul
    ∃ (r : ℕ) (χ : lieSpace a (n+1) → Fin r → F), Continuous χ ∧ (∀ (g : G) y, χ (g • y) = χ y) ∧
      χ ⁻¹' {χ 0} = {y : lieSpace a (n+1) | IsNilpotent y.val} ∧
      ∀ x : lieSpace a (n+1), IsNilpotent x.val → x.val ^ n ≠ 0 →
        IsClosed ({y : lieSpace a (n+1) | IsNilpotent y.val} \ orbit G x)

end Langlands.Endoscopy.Generic
