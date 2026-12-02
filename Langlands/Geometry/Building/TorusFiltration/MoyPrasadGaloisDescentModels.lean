import Langlands.Geometry.Building.TorusFiltration.GaloisStability
import Langlands.Geometry.Building.TorusFiltration.GaloisStatements
import Langlands.Geometry.Building.TorusFiltration.KernelImage
import Langlands.Geometry.Building.TorusFiltration.KernelImageProof
import Langlands.BruhatTits.IntegralModels.UnramifiedModelAxioms
import Langlands.GroupScheme.IntegralModel.SpecialFibreKernelDescent
import Langlands.GroupScheme.IntegralModel.SpecialFibreKernelIso
import Langlands.GroupScheme.IntegralModel.UnramifiedSmoothHomExtensionProof

/-! # Descended integral models for the torus quotient -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.IntegralModel
open Langlands.BruhatTits.IntegralModels Langlands.LocalGalois.Separable
open scoped ValuativeRel NNReal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (S : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "T" => torusUnramifiedBaseChange F S

private local instance descentModelsIntegerAlgebra : Algebra ↥𝒪[F] O :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance descentModelsIntegerScalarTower : IsScalarTower ↥𝒪[F] O K :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

/-- The integral homomorphism obtained by extending the coefficients of a
model map over the generic identity. -/
def torusModelHomUnramified {M N : IntegralModel ↥𝒪[F] F S.toGrp}
    (φ : N.Hom M (𝟙 S.toGrp)) :
    N.baseChangeUnramified.Hom M.baseChangeUnramified (𝟙 (T).toGrp) :=
  (φ.baseChangeCoefficients O K).ofGenericEq (CategoryTheory.Functor.map_id _ _)

variable [IsAffine (torusUnramifiedBaseChange F S).X.left] (hS : IsTorus S.toGrp)

local notation "hT" => IsTorus.baseChange hS

/-- Descent of the two minimal congruent models gives a compatible pair and
its actual comparison, with smooth full special-fibre kernel after extension. -/
theorem exists_descendedMinimalCongruentComparison
    (hD : MinimalCongruentUnramifiedDescentStatement.{u})
    (hImage : MinimalCongruentKernelImageStatement.{u}) (r s : ℝ≥0) (hrs : r < s) :
    ∃ (M N : IntegralModel ↥𝒪[F] F S.toGrp) (φ : N.Hom M (𝟙 S.toGrp)),
      M.IsSmooth ∧ N.IsSmooth ∧
      M.baseChangeUnramified.integralPoints = minimalCongruentPoints F T hT r ∧
      N.baseChangeUnramified.integralPoints = minimalCongruentPoints F T hT s ∧
      ConnectedSpace M.baseChangeUnramified.specialFibre.X.left ∧
      ConnectedSpace N.baseChangeUnramified.specialFibre.X.left ∧
      Smooth (GroupScheme.kernel (torusModelHomUnramified F S φ).specialFibreMap).X.hom := by
  let P := minimalCongruentModel F T hT r
  let Q := minimalCongruentModel F T hT s
  obtain ⟨M, hM, ⟨e⟩, _⟩ := (hD F S hS r).2 P.val P.property.1 P.property.2.2
  obtain ⟨N, hN, ⟨d⟩, _⟩ := (hD F S hS s).2 Q.val Q.property.1 Q.property.2.2
  have hp := e.integralPoints_eq.trans P.property.2.2
  have hq := d.integralPoints_eq.trans Q.property.2.2
  obtain ⟨φ⟩ := nonempty_hom_of_unramified_le unramifiedSmoothHomExtension N M hN
    (hq.le.trans ((minimalCongruentPoints_antitone F T hT hrs.le).trans hp.ge))
  have hConn (a : ℝ≥0) : (minimalCongruentModel F T hT a).val.HasConnectedSpecialFibre :=
    (minimalCongruentModel F T hT a).val.hasConnectedSpecialFibre_of_geometricallyConnected
      ((minimalCongruentModel F T hT a).val.hasGeometricallyConnectedSpecialFibre_of_geometricallyConnected
        (minimalCongruentModel F T hT a).property.2.1)
  let : ConnectedSpace P.val.specialFibre.X.left := hConn r
  let : ConnectedSpace Q.val.specialFibre.X.left := hConn s
  have hK := hImage F T hT r s hrs
  refine ⟨M, N, φ, hM, hN, hp, hq, ?_, ?_, ?_⟩
  · exact DynamicConnected.connectedSpace_of_iso e.specialFibreIso
  · exact DynamicConnected.connectedSpace_of_iso d.specialFibreIso
  · exact (d.specialFibreKernel_properties e (torusModelHomUnramified F S φ)
      (minimalCongruentModelHom F T hT hrs.le) ⟨hK.1, hK.2.1, hK.2.2.1⟩).1

/-- The comparison of `exists_descendedMinimalCongruentComparison` without
hypotheses: the descent assertion and Proposition B.10.15 are supplied by
`minimalCongruentUnramifiedDescentStatement` and `minimalCongruentKernelImage`. -/
theorem exists_descendedMinimalCongruentComparison' (r s : ℝ≥0) (hrs : r < s) :
    ∃ (M N : IntegralModel ↥𝒪[F] F S.toGrp) (φ : N.Hom M (𝟙 S.toGrp)),
      M.IsSmooth ∧ N.IsSmooth ∧
      M.baseChangeUnramified.integralPoints = minimalCongruentPoints F T hT r ∧
      N.baseChangeUnramified.integralPoints = minimalCongruentPoints F T hT s ∧
      ConnectedSpace M.baseChangeUnramified.specialFibre.X.left ∧
      ConnectedSpace N.baseChangeUnramified.specialFibre.X.left ∧
      Smooth (GroupScheme.kernel (torusModelHomUnramified F S φ).specialFibreMap).X.hom :=
  exists_descendedMinimalCongruentComparison F S hS minimalCongruentUnramifiedDescentStatement
    minimalCongruentKernelImage r s hrs

end Langlands.Geometry.Building
