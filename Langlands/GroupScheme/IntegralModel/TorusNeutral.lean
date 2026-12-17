import Langlands.BruhatTits.IntegralModels.UnramifiedTorusBoundedModelProof
import Langlands.BruhatTits.IntegralModels.RelativeComponentFunctoriality
import Langlands.Geometry.Building.UnramifiedFixedPointStabilizer
import Langlands.GroupScheme.IntegralModel.RelativeComponentConstruction
import Langlands.GroupScheme.IntegralModel.UnramifiedSmoothDescentProof
import Langlands.GroupScheme.IntegralModel.UnramifiedSmoothHomExtensionProof
import Langlands.GroupScheme.Torus.BaseChange
import Langlands.GroupScheme.Torus.MultiplicativeTypeGeometry
import Langlands.GroupScheme.GeometricConnectedness

/-! # Neutral models of tori over local fields -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.Geometry.Building Langlands.LocalGalois.Separable
open Langlands.BruhatTits.IntegralModels Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme.IntegralModel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- A smooth torus model with the full bounded group of unramified points,
together with its relative identity component. -/
structure BoundedTorusModel extends RelativeComponentModelData ↥𝒪[F] F T.toGrp where
  isTorus : IsTorus T.toGrp
  points : full.baseChangeUnramified.integralPoints =
    characterValuationKernel (MaximalUnramified.valuation F)
      (baseChanged F (inertiaFixedField F) T.toGrp)

namespace BoundedTorusModel

/-- Descend a smooth bounded model over the maximal unramified extension
and take its relative identity component. -/
theorem nonempty (hT : IsTorus T.toGrp) : Nonempty (BoundedTorusModel T) := by
  let U := (CommGroupScheme.baseChange (baseMap F (inertiaFixedField F))).obj T
  have hU : IsTorus U.toGrp := hT.baseChange (K := inertiaFixedField F)
  have : IsAffine U.X.left := hU.isMultiplicativeType.isAffine
  obtain ⟨M, hM, he⟩ := unramifiedTorusBoundedModel F U hU
  rw [← characterValuationKernel_eq_of_isEquiv (MaximalUnramified.valuation_isEquiv F)] at he
  have hs (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) (x) (hx : x ∈ M.integralPoints) :
      rationalConjugate F (inertiaFixedField F) T.toGrp σ x ∈ M.integralPoints := by
    rw [he] at hx ⊢
    exact (rationalConjugate_mem_characterValuationKernel_iff F _ T.toGrp _ σ
      (MaximalUnramified.valuation_galois F σ) x).mpr hx
  obtain ⟨N, hN, ⟨e⟩⟩ := unramifiedSmoothModelDescent F T.toGrp M hM hs
  have : Smooth T.toGrp.X.hom := hT.smooth
  have : IsAffineHom T.toGrp.X.hom := hT.isMultiplicativeType.isAffineHom
  have : ConnectedSpace T.toGrp.X.left := hT.connectedSpace
  have : GeometricallyConnected T.toGrp.X.hom := geometricallyConnected_of_connected _
  obtain ⟨D, hD, _⟩ := N.exists_relativeComponentModelData hN
  refine ⟨⟨D, hT, ?_⟩⟩
  rw [hD]
  exact e.integralPoints_eq.trans he

variable {T} {U : CommGroupScheme (Spec (CommRingCat.of F))}
  (D : BoundedTorusModel T) (E : BoundedTorusModel U)

theorem connected : ConnectedSpace D.neutral.specialFibre.X.left := by
  have := D.toRelativeComponentModelData.neutral_geometricallyConnected
  exact connectedSpace_baseChange_of_geometricallyConnected D.neutral.group (residueBaseMap ↥𝒪[F])

/-- All homomorphisms of tori preserve the full unramified bounded groups,
so they extend to the full models. -/
def fullMap (f : T.toGrp ⟶ U.toGrp) : D.full.Hom E.full f := by
  apply Classical.choice
  apply unramifiedSmoothHomExtension F _ _ f D.full E.full D.full_smooth
  rw [D.points, E.points]
  exact fun _ hx => IntegerValuation.map_mem_characterValuationKernel _ _ hx

/-- Restriction to the relative identity components with the same generic map. -/
def neutralMap (f : T.toGrp ⟶ U.toGrp) : D.neutral.Hom E.neutral f := by
  have := D.toRelativeComponentModelData.neutral_geometricallyConnected
  apply E.toRelativeComponentModelData.toNeutral
  simpa only [Category.id_comp] using D.inclusion.comp (D.fullMap E f)

/-- The neutral subgroup of rational points is independent of the model. -/
theorem neutralPoints_eq (D' : BoundedTorusModel T) :
    D.neutral.integralPoints = D'.neutral.integralPoints := by
  have h (A B : BoundedTorusModel T) : A.neutral.integralPoints ≤ B.neutral.integralPoints := by
    intro x hx
    simpa [rationalPoints.map] using (A.neutralMap B (𝟙 _)).map_mem_integralPoints hx
  exact le_antisymm (h D D') (h D' D)

end BoundedTorusModel
end Langlands.GroupScheme.IntegralModel
