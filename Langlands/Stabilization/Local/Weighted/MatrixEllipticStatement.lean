import Langlands.Stabilization.Local.Weighted.EndoscopicIndex
import Langlands.Stabilization.StandardModel.SigmaData
import Langlands.Endoscopy.Generic.Semisimple

/-! # Ellipticity detected by the local matrix center index -/

namespace Langlands.Stabilization.Local.Weighted
open Endoscopy.Data Endoscopy.Parameter

universe u

/-- For algebraic matrix dual groups, the elliptic case of the local coefficient
is exactly the finite-index case. -/
def MatrixEllipticLaws : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (D : EndoscopicDatum L a),
    L.toMatrixLGroup.Algebraic →
    StandardModel.Algebraic (Coefficient.fixedH D) ∧
    (D.IsElliptic ↔ matrixCenterIndex D ≠ 0) ∧
    ∀ m, endoscopicFactor D.IsElliptic m (matrixCenterIndex D) =
      (m : ℂ) / (matrixCenterIndex D : ℂ)

#check Langlands.Stabilization.Local.Weighted.MatrixEllipticLaws
end Langlands.Stabilization.Local.Weighted
