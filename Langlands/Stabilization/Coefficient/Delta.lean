import Langlands.Stabilization.Coefficient.FixedCoordinates

/-! # Central index calculation in Mœglin–Waldspurger VI.6.2 -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter

universe u

/-- The connected-centre and full-centre indices occur with opposite exponents. -/
def DeltaStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    (_ : GlobalData F D),
    let U := fixedG L
    let V := fixedH D
    let R := D.dual ⊔ neutral U
    let B := D.dual ⊔ U
    overlap D = neutral U ⊓ V ∧ neutral V ≤ neutral U ∧
    neutral (overlap D) = neutral V ∧ U ≤ D.outKernel ∧
    0 < componentOrder (overlap D) ∧ 0 < barredCentreOrder D ∧ 0 < R.relIndex B ∧
    delta D = (componentOrder U : ℚ) / (neutral U).relIndex V ∧
    delta D = (R.relIndex B : ℚ) / barredCentreOrder D

end Langlands.Stabilization.Coefficient
