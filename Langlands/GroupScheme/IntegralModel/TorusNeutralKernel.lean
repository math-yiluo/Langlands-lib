import Langlands.BruhatTits.IntegralModels.RelativeComponent
import Langlands.Geometry.Building.Kottwitz.TorusMap
import Langlands.Geometry.Building.MaximalUnramifiedValuation

/-! # The unramified integral kernel of the torus Kottwitz map -/

noncomputable section
namespace Langlands.GroupScheme.IntegralModel

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped _root_.CategoryTheory.MonObj
open Langlands.BruhatTits.IntegralModels Langlands.LocalGalois.Separable
open Langlands.Geometry.Building Langlands.Geometry.Building.Kottwitz GaloisPointComparison

universe u

/-- For a torus over a nonarchimedean local field, take a smooth model over
unramified integers realizing the full bounded subgroup. Its relative identity
component realizes the kernel of the geometric Kottwitz homomorphism. -/
def TorusNeutralKernelStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp),
    let U := inertiaFixedField F
    ∀ (D : RelativeComponentModelData (fixedFieldIntegers F) U (baseChanged F U T.toGrp)),
      D.full.integralPoints = characterValuationKernel (MaximalUnramified.valuation F)
        (baseChanged F U T.toGrp) →
      D.neutral.integralPoints = (torusKottwitz F F T hT).ker.comap
        (baseChangeCoeffEquiv F U T.toGrp).toMonoidHom

end Langlands.GroupScheme.IntegralModel
