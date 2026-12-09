import Langlands.Geometry.Building.UnramifiedDepth.Finite.CoefficientFields
import Langlands.Geometry.Building.UnramifiedDepth.Finite.LiftDepthComparison
import Langlands.Geometry.Building.UnramifiedDepth.Finite.TwistedTower
import Langlands.Geometry.Building.TameDescent.UpperGroupComparison

/-! # Finite unramified comparison at the points of the depth model lifts -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 120000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Geometry.Building

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l]
  [Algebra l (SeparableClosure F)] [IsScalarTower F l (SeparableClosure F)]
  [finiteAlg : Algebra l (inertiaFixedField F)] [IsScalarTower F l (inertiaFixedField F)]
  [IsScalarTower l (inertiaFixedField F) (SeparableClosure F)]
  [upperAlg : Algebra (inertiaFixedField l) (inertiaFixedField F)]
  [upperTower : @IsScalarTower l (inertiaFixedField l) (inertiaFixedField F)
    inferInstance upperAlg.toSMul finiteAlg.toSMul]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "Kₗ" => inertiaFixedField l
local notation "Kꜰ" => inertiaFixedField F
local notation "Ωₗ" => SeparableClosure l
local notation "Ωꜰ" => SeparableClosure F
local notation "Gₗ" => baseChanged F l G
local notation "G_K" => baseChanged F (inertiaFixedField F) G

variable {P : ParahoricBuildingData G} {Q : ParahoricBuildingData (baseChanged F l G)}
  {t : P.UnramifiedComparisonTorus} {s : Q.UnramifiedComparisonTorus}
  (A : t.ApartmentLift) (B : s.ApartmentLift)

private local instance source_torus_mono : Mono B.buildingData.i.hom.hom.left :=
  mono_of_isMaximalSplitTorus B.buildingData.isMaximalSplitTorus

private local instance target_torus_mono : Mono A.buildingData.i.hom.hom.left :=
  mono_of_isMaximalSplitTorus A.buildingData.isMaximalSplitTorus

/-- Every base apartment point has a corresponding point in a translated
finite-field apartment, with a matching comparison of the lifted depth groups
and Lie lattices. -/
theorem exists_depthComparison_of_finiteUnramified
    (h : IsRamificationIndex F l 1)
    (he : ∀ a : Kₗ, algebraMap Kₗ Kꜰ a = h.inertiaFixedFieldEquiv a)
    (x : P.Apartment) :
    ∃ (q : rationalPoints Gₗ) (y : Q.Apartment),
      let θ := upperGroupPointMap F l Kₗ Kꜰ G
      (∃ (c : rationalPoints G_K) (a : B.buildingData.Apartment ≃ᵃ[ℝ] A.buildingData.Apartment)
        (E : B.buildingData.ReducedBuilding ≃ A.buildingData.ReducedBuilding),
        B.buildingData.apartment.IsChartIso A.buildingData.apartment θ c a E ∧
        E (B.buildingMap (q • Q.apartmentMap y)) = A.buildingMap (P.apartmentMap x)) ∧
      IdentifiesLiftDepths A B x y
        (translatedUpperPointMap F l Kₗ Kꜰ G q)
        (translatedUpperLieMap l Kₗ Kꜰ (towerBaseChangeIso F l Kꜰ G).hom
          (fixedFieldIntegers l) (fixedFieldIntegers F) q) := by
  let e := h.inertiaFixedFieldEquiv
  let f := finiteUnramifiedSeparableClosureEquiv (F := F) (l := l)
  have halg : algebraMap Kₗ Kꜰ = e.toRingEquiv.toRingHom := RingHom.ext he
  have hbij : Function.Bijective (algebraMap Kₗ Kꜰ) := by
    rw [halg]
    exact e.bijective
  have horder (a : Kₗˣ) : IntegerValuation.order (MaximalUnramified.valuation F)
      (Units.map (algebraMap Kₗ Kꜰ).toMonoidHom a) =
        IntegerValuation.order (MaximalUnramified.valuation l) a := by
    unfold IntegerValuation.order
    rw [IntegerValuation.orderUnits_toAdd, IntegerValuation.orderUnits_toAdd]
    change (((-WithZero.log (MaximalUnramified.valuation F
      (algebraMap Kₗ Kꜰ (a : Kₗ)))) : ℤ) : ℝ) = _
    rw [he, h.inertiaFixedFieldEquiv_valuation e]
  have hcomm : (algebraMap Kꜰ Ωꜰ).comp (algebraMap Kₗ Kꜰ) =
      f.toRingEquiv.toRingHom.comp (algebraMap Kₗ Ωₗ) := by
    rw [halg]
    exact h.inertiaFixedFieldEquiv_commutes
  have hv := h.separableClosureEquiv_addValuation f
  have ht (σ : Kₗ ≃ₐ[l] Kₗ) (z : Kₗ) :
      algebraMap Kₗ Kꜰ (σ z) = (e.autCongr σ) (algebraMap Kₗ Kꜰ z) := by
    rw [he (σ z), he z]
    change e (σ z) = (e.autCongr σ) (e z)
    rw [AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      AlgEquiv.symm_apply_apply]
  exact exists_identifiesLiftDepths_of_fieldIso A B (upperGroupIso F l Kₗ Kꜰ G)
    (towerBaseChangeIso F l Kꜰ G).hom rfl
    hbij horder f.toRingEquiv hcomm hv (fun σ => (e.autCongr σ).restrictScalars F)
    (fun σ => upperGroupPointMap_conjugate F l Kₗ Kꜰ G σ (e.autCongr σ) (ht σ)) x

end Langlands.Geometry.Building
