import Langlands.Geometry.Building.KPMoyPrasadLieLattices
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadProduct

/-! # Comparison of the chosen Moy–Prasad models -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel Pointwise
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Geometry.Building.ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder)
  (x : P.Apartment)

local instance : IsAffineHom (baseChanged F (inertiaFixedField F) G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (baseMap F (inertiaFixedField F)))
  infer_instance

local notation "model" => P.moyPrasadModel hG hP h x

/-- The selected integral models have decreasing maximal-unramified point subgroups. -/
theorem moyPrasadModel_unramifiedIntegralPoints_antitone :
    Antitone (fun r => (model r).baseChangeUnramified.integralPoints) := by
  intro r s hrs
  change (model s).baseChangeUnramified.integralPoints ≤
    (model r).baseChangeUnramified.integralPoints
  rw [P.moyPrasadModel_unramifiedIntegralPoints, P.moyPrasadModel_unramifiedIntegralPoints]
  let L := P.unramifiedApartmentLift.2
  exact L.buildingData.moyPrasadWith_antitone
    (L.buildingData.minimalCongruentTorusFiltration_antitone L.centralizer_isTorus)
    (L.e x) hrs

/-- Comparison of the selected models extends the identity of the generic group. -/
def moyPrasadModelHom {r s : ℝ≥0} (hrs : r ≤ s) : (model s).Hom (model r) (𝟙 G) :=
  Classical.choice (IntegralModel.unramifiedSmoothHomExtension F G G (𝟙 G) _ _
    (P.moyPrasadModel_isSmooth hG hP h x s) (fun g hg => by
      rw [CategoryTheory.Functor.map_id]
      simpa only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using
        P.moyPrasadModel_unramifiedIntegralPoints_antitone hG hP h x hrs hg))

/-- The Lie lattices of the selected models decrease with depth. -/
theorem moyPrasadLie_antitone : Antitone (P.moyPrasadLie hG hP h x) :=
  fun _ _ hrs => (P.moyPrasadModelHom hG hP h x hrs).lieLattice_le_of_id

end Langlands.Geometry.Building.ParahoricBuildingData
