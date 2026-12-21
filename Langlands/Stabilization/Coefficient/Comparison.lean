import Langlands.Stabilization.Coefficient.ArthurDeterminant
import Langlands.Stabilization.Coefficient.Automorphisms
import Langlands.Stabilization.Coefficient.KerOne

/-! # Comparison of the global coefficients for an elliptic endoscopic datum -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

universe u

/-- The central-index formula for the MW coefficient, the determinant relating it to
KS, and the two lifting indices relating it to Arthur's formula. -/
def MWArthurCoefficientStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {F : Type} [Field F] [NumberField F]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
    (A : GlobalData F D),
    L.toMatrixLGroup.IsReductiveModel → HasDiagonalCartan D.dual →
    let r := kappaRestriction A.θ
    let q := centralDefect D
    let d := A.θ.toLinearMap - 1
    0 < k A ∧ 0 < mwCoefficient A ∧ 0 < arthurCoefficient A ∧ 0 < ksCoefficient A ∧
    mwCoefficient A = (j A)⁻¹ * (barredAutOrder D : ℚ)⁻¹ * k A * (barredCentreOrder D : ℚ)⁻¹ ∧
    ksCoefficient A = j A * mwCoefficient A ∧
    arthurCoefficient A = (r.range.index : ℚ) * q * mwCoefficient A ∧
    (q : ℚ) * ksCoefficient A = (componentOrder (kappaG L) : ℚ) * arthurCoefficient A ∧
    (mwCoefficient A = arthurCoefficient A ↔ Function.Surjective r ∧ q = 1) ∧
    (fixedG L = center L.toMatrixLGroup →
      (A.θ = 1 ∨ Function.Injective d ∨ LinearMap.ker d ⊔ movingLattice A.θ = ⊤) →
      mwCoefficient A = arthurCoefficient A ∧
      arthurCoefficient A = (componentOrder (kappaG L) : ℚ)⁻¹ * ksCoefficient A ∧
      arthurCoefficient A = (j A)⁻¹ * ksCoefficient A)

end Langlands.Stabilization.Coefficient
