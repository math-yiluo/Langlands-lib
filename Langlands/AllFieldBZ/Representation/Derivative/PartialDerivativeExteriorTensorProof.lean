import Langlands.AllFieldBZ.Representation.Derivative.PartialDerivativeExteriorTensorStatement
import Langlands.AllFieldBZ.Representation.Derivative.TopLocalizationComparison
import Langlands.Representation.Derivative.PartialDerivativeTensorLocalization

/-! The partial derivative of an exterior tensor product over a local field. -/

namespace Langlands.AllFieldBZ.Derivative

open CategoryTheory
open Langlands.Derivative.PartialTensor (firstFactorFunctor localizationTensorIso)

universe uF uV

/-- Partial differentiation of an exterior tensor is naturally the tensor of
its first factor with the normalized top derivative of its second factor. -/
theorem partialDerivativeExteriorTensor : PartialDerivativeExteriorTensorStatement.{uF,uV} := by
  intro F T
  let _ := T.topology
  intro ψ a b
  exact ⟨localizationTensorIso ψ.complex a b ≪≫
    Functor.isoWhiskerRight
      (NatIso.prod (Iso.refl (𝟭 _)) (TopLocalization.topLocalizationIso T ψ b))
      firstFactorFunctor⟩

end Langlands.AllFieldBZ.Derivative
