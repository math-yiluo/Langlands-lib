import Langlands.Endoscopy.Generic.EvenOrbit

/-! # The nilpotent fiber of the even special orthogonal adjoint action -/

namespace Langlands.Endoscopy.Generic
open MulAction EvenOrthogonal

/-- Regular nilpotent orbits are open in the invariant fiber through zero. -/
def EvenOrbitOpenStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) (d : Fˣ),
    let G := evenPoints m d
    letI := evenAdjoint m d
    ∃ (r : ℕ) (χ : lieSpace m d → Fin r → F), Continuous χ ∧ (∀ (g : G) y, χ (g • y) = χ y) ∧
      χ ⁻¹' {χ 0} = {y : lieSpace m d | IsNilpotent y.val} ∧
      ∀ x : lieSpace m d, IsNilpotent x.val → x.val ^ (2*m) ≠ 0 →
        IsClosed ({y : lieSpace m d | IsNilpotent y.val} \ orbit G x)

end Langlands.Endoscopy.Generic
