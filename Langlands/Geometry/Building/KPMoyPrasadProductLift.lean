import Langlands.Geometry.Building.KPMoyPrasadUnramifiedLiftTransport
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadApartmentIndependenceProof
import Langlands.Geometry.Building.KPMoyPrasadCongruenceExistence
import Langlands.Geometry.Building.KPMoyPrasadModelComparison
import Langlands.Geometry.Building.KPWeaklyInducedTorus
import Langlands.Geometry.Building.UnramifiedSharpTorusConjugacyProof
import Langlands.GroupScheme.Rational.MaximalTorusFiniteType
import Langlands.GroupScheme.Rational.QuasiSplitMaximalTorusCentralizerProof
import Langlands.GroupScheme.SimplyConnected.DerivedCoverProof
import Langlands.GroupScheme.IntegralModel.VectorModelLieLattice
import Langlands.GroupScheme.IntegralModel.LieLatticeDescent
import Langlands.BruhatTits.IntegralModels.UnramifiedSpecialFibreKernel

/-! # The depth models and tori in unramified apartment lifts -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "Kᵤ" => inertiaFixedField F
local notation "H" => baseChanged F Kᵤ G

private local instance : IsAffineHom (H).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F Kᵤ))
  infer_instance

/-- Weak inducedness of one maximally split maximal torus gives weak inducedness of
the centralizer torus in any unramified apartment. -/
theorem centralizer_isWeaklyInduced (B : BuildingData F H) (hT : IsTorus B.centralizer.Z)
    (hWeak : HasWeaklyInducedMaximallySplitTorus F G) :
    IsWeaklyInducedTorus F (B.centralizerTorus hT) := by
  let : Smooth (H).X.hom := B.isConnectedReductive.smooth
  obtain ⟨T, j, hj, i, hi⟩ := exists_maximalTorus_extension_of_finiteType H B.i
    B.isMaximalSplitTorus.1.1.isTorus B.isMaximalSplitTorus.1.2
  have hre := quasiSplitMaximalTorusCentralizer Kᵤ H
    (unramifiedQuasiSplit_of_henselianDiscrete henselianDiscreteQuasiSplit
      F H B.isConnectedReductive) T B.S j B.i i hj B.isMaximalSplitTorus hi
  have hmax : IsMaximallySplitMaximalTorus j := ⟨hj, B.S, B.i, i, B.isMaximalSplitTorus, hi⟩
  obtain ⟨T', j', hj', hW⟩ := hWeak
  obtain ⟨D, C, d, π, hcov⟩ := simplyConnectedDerivedCoverExistence Kᵤ H B.isConnectedReductive
  obtain ⟨g, -, e, -⟩ := unramifiedSharpTorusConjugacy F H D C d π hcov T T' j j' hmax hj'
  exact IsWeaklyInducedTorus.of_iso F (B.centralizer.isRepresentedBy.isoOfIsRepresentedBy hre ≪≫ e) hW

end MaximalUnramified.BuildingData

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment)

local notation "Kᵤ" => inertiaFixedField F
local notation "Oᵤ" => fixedFieldIntegers F
local notation "H" => baseChanged F Kᵤ G
local notation "model" => P.moyPrasadModel hG hP h x

private local instance : Algebra ↥𝒪[F] Oᵤ :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance : IsScalarTower ↥𝒪[F] Oᵤ Kᵤ :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance : IsAffineHom (H).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F Kᵤ))
  infer_instance

private theorem automorphismMapsPoint_refl : P.AutomorphismMapsPoint (Iso.refl G) x x := by
  refine ⟨1, AffineEquiv.refl ℝ _, Equiv.refl _, ?_, rfl⟩
  have he : rationalPoints.map (𝟙 G) = MonoidHom.id _ := MonoidHom.ext fun g => by
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id, MonoidHom.id_apply]
  rw [Iso.refl_hom, he]
  exact KPApartmentData.IsChartIso.refl P.apartment

include hP in
/-- Transport of the identity relates the chosen lift to any other lift of the same point. -/
theorem identityMapsMoyPrasadLift (htransport : MoyPrasadUnramifiedLiftTransportStatement.{u})
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift) :
    P.unramifiedApartmentLift.2.buildingData.AutomorphismMapsPoint L.buildingData
      (Iso.refl _) (P.unramifiedApartmentLift.2.e x) (L.e x) := by
  simpa only [AutomorphismMapsLiftedPoint, Functor.mapIso_refl] using
    htransport F G P hP (Iso.refl G) x x (P.automorphismMapsPoint_refl x)
      P.unramifiedApartmentLift.1 t P.unramifiedApartmentLift.2 L

/-- At every depth the scalar extension of the chosen model has the integral points
of any unramified lift. -/
theorem moyPrasadModel_unramifiedIntegralPoints_inLift
    (htransport : MoyPrasadUnramifiedLiftTransportStatement.{u})
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift) (v : ℝ≥0) :
    (model v).baseChangeUnramified.integralPoints =
      L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) v := by
  let L₀ := P.unramifiedApartmentLift.2
  rw [P.moyPrasadModel_unramifiedIntegralPoints]
  apply minimalCongruentMoyPrasadApartmentIndependence F H L₀.buildingData L.buildingData
    L₀.centralizer_isTorus L.centralizer_isTorus (L₀.e x) (L.e x) ?_ v
  simpa only [MaximalUnramified.BuildingData.IsSameBuildingPoint,
    MaximalUnramified.BuildingData.AutomorphismMapsPoint, Iso.refl_trans] using
    P.identityMapsMoyPrasadLift hP x htransport L

/-- The Lie lattice in a lift equals the Lie lattice of the scalar extension of the
chosen base-field model. Both models are smooth and have the same integral points. -/
theorem moyPrasadDepthLie_eq_baseChange_inLift
    (htransport : MoyPrasadUnramifiedLiftTransportStatement.{u})
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift) (v : ℝ≥0) :
    L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) v =
      (model v).baseChangeUnramified.lieLattice := by
  let N := L.buildingData.moyPrasadDepthModel L.centralizer_isTorus (L.e x) v
  have hN : N.model.integralPoints = (model v).baseChangeUnramified.integralPoints :=
    N.points_eq.trans (P.moyPrasadModel_unramifiedIntegralPoints_inLift hG hP h x htransport L v).symm
  exact IntegralModel.lieLattice_eq_of_integralPoints_eq
    (IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F)
    N.smooth ((model v).isSmooth_baseChange Oᵤ Kᵤ (P.moyPrasadModel_isSmooth hG hP h x v)) hN

include hG hP in
/-- Membership in the depth subgroup of any lift reflects membership over the base field. -/
theorem rationalExtend_mem_moyPrasad_inLift_iff
    (htransport : MoyPrasadUnramifiedLiftTransportStatement.{u})
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift) (v : ℝ≥0) (g : rationalPoints G) :
    rationalExtend F Kᵤ G g ∈ L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) v ↔
      g ∈ P.minimalCongruentMoyPrasad h x v := by
  rw [← P.moyPrasadModel_unramifiedIntegralPoints_inLift hG hP h x htransport L v,
    ← P.moyPrasadModel_integralPoints hG hP h x v]
  exact (model v).mem_integralPoints_rationalExtend_iff_unramified g

/-- Membership in the depth Lie lattice of any lift reflects membership over the base field. -/
theorem baseChangeMap_mem_moyPrasadDepthLie_inLift_iff
    (htransport : MoyPrasadUnramifiedLiftTransportStatement.{u})
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift) (v : ℝ≥0) (X : GenericLie ↥𝒪[F] G) :
    GenericLie.baseChangeMap ↥𝒪[F] Oᵤ Kᵤ G X ∈
      L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x) v ↔
      X ∈ P.moyPrasadLie hG hP h x v := by
  rw [P.moyPrasadDepthLie_eq_baseChange_inLift hG hP h x htransport L v]
  exact (model v).baseChangeMap_mem_lieLattice_baseChangeUnramified_iff X

include hG hP h in
/-- The depth Lie lattices in a lift decrease with depth. -/
theorem moyPrasadDepthLie_inLift_antitone
    (htransport : MoyPrasadUnramifiedLiftTransportStatement.{u})
    {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift) :
    Antitone (L.buildingData.moyPrasadDepthLie L.centralizer_isTorus (L.e x)) := by
  intro r s hrs
  rw [P.moyPrasadDepthLie_eq_baseChange_inLift hG hP h x htransport L r,
    P.moyPrasadDepthLie_eq_baseChange_inLift hG hP h x htransport L s]
  exact (P.moyPrasadModelHom hG hP h x hrs).baseChangeUnramifiedId.lieLattice_le_of_id

end ParahoricBuildingData

end Langlands.Geometry.Building
