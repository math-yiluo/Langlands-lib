import Langlands.Stabilization.Coefficient.Comparison

/-! # Trivial twist and trivial character -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

universe u

/-- All four coefficients coincide on an ordinary elliptic datum. -/
def ArthurKottwitzCoefficientStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L : MatrixLGroup W} {D : StandardEndoscopicDatum L} (A : GlobalData F D),
    L.IsReductiveModel → HasDiagonalCartan D.dual →
    A.θ = 1 ∧ j A = 1 ∧ componentOrder (kappaG L.untwisted) = 1 ∧
    centralDefect D = 1 ∧ barredAutOrder D = Nat.card D.Out ∧
    ksAmbient A = A.G.tau ∧
    mwCoefficient A = arthurCoefficient A ∧
    arthurCoefficient A = kottwitzCoefficient A ∧
    ksCoefficient A = kottwitzCoefficient A ∧ 0 < kottwitzCoefficient A

end Langlands.Stabilization.Coefficient
