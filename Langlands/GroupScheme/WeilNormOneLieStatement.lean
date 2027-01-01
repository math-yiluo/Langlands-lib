import Langlands.GroupScheme.WeilNormOneComparisonStatement
import Langlands.GroupScheme.LieNormOneStatement
import Langlands.GroupScheme.Lie.ScalarExtension

/-! # Tangent coordinates for Weil restrictions of norm-one groups -/

noncomputable section
universe u
open AlgebraicGeometry
open scoped TensorProduct

namespace Langlands.GroupScheme
open scoped Lie.FieldLie
open CentralSimpleUnits CentralSimple

/-- Trace-zero coordinates on a Weil restriction, including the point formula
for the scalar extension of every tangent vector. -/
def WeilNormOneLieStatement : Prop :=
  ∀ (k E A : Type u) [Field k] [Field E] [Algebra k E] [FiniteDimensional k E]
    [Ring A] [Algebra E A] [Algebra k A] [IsScalarTower k E A]
    [FiniteDimensional E A] [Algebra.IsCentral E A] [IsSimpleRing A],
    let G := AffineWeil.groupScheme k E (normOne E A)
    letI : IsAffineHom G.X.hom := isAffineHom_of_isAffine _
    let T := LinearMap.ker (reducedTraceLinear E A)
    ∃ e : Additive (lieKernel G k) ≃ₗ[k] T,
      (∀ x y, (e ⁅x, y⁆).val = (e x).val * (e y).val - (e y).val * (e x).val) ∧
      ∀ (L : Type u) [Field L] [Algebra k L] (z : L ⊗[k] Additive (lieKernel G k)),
        weilNormOneTensor k E A (DualNumber L) (Lie.kernelScalarExtension G L z).toMul.val =
          1 + (DualNumber.eps : DualNumber L) •
            Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L (DualNumber L)) (AlgHom.id k A)
              (((T.subtype.restrictScalars k).comp e.toLinearMap).baseChange L z)

end Langlands.GroupScheme
