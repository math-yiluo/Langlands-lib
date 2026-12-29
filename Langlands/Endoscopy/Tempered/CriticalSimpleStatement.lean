import Langlands.Stabilization.StandardModel.CriticalCoefficients

/-! # Centre models at a simple twisted site -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Tempered
open Data Parameter Langlands.Stabilization Langlands.Stabilization.Coefficient

universe u

/-- In a split or quadratic general linear ambient group, if the endoscopic
dual centre lies in the ambient dual centre, both actions on the centre
modules have cyclic image. Together with finiteness of the outer group this
gives the coefficient hypotheses of the simple comparison. -/
def CriticalSimpleStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    (A : Coefficient.GlobalData F D), StandardModel.ClassicalGLTwist L →
    centreH D ≤ center L.toMatrixLGroup → Finite D.Out → StandardModel.SimpleTwist A

end Langlands.Endoscopy.Tempered
