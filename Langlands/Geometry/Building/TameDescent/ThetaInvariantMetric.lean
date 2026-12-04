import Langlands.Geometry.Building.TameDescent.FiniteGroupChartAction
import Langlands.Geometry.Metric.KPBoundedSetStabilizerProof
import Langlands.Geometry.Metric.KPCompleteNPCGeodesicProof

/-! # A complete building metric invariant under a chart action -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable Langlands.Geometry.Metric.KP

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
    {B : BuildingData F H} {Θ : Type u} [Group Θ]
    {θ : Θ →* Aut H} {ρ : Θ →* Equiv.Perm B.ReducedBuilding}

/-- A classical choice of a complete NPC metric invariant under the chart action
and the rational-point action. The retraction metric witnesses existence. -/
def thetaInvariantMetric (hρ : IsThetaBuildingAction F θ B ρ) :
    {R : B.CompleteNPCMetric // ∀ t, letI := R.metric; Isometry (ρ t)} := by
  refine Classical.choice ?_
  obtain ⟨d, hsmul, hapt, hret⟩ := retractionDistance F H B
  obtain ⟨m, hm, hcomplete, hnpc, hiso⟩ :=
    B.exists_metric_of_retractionDistance (commonApartments F H B) hsmul hapt hret
  let : MetricSpace B.ReducedBuilding := m
  let : IsIsometricSMul (rationalPoints H) B.ReducedBuilding := hiso
  let R : B.CompleteNPCMetric :=
    { metric := m, complete := hcomplete, nonpositivelyCurved := hnpc, isometric := hiso }
  have hapartment (a b : B.Apartment) :
      dist (B.apartmentMap a) (B.apartmentMap b) = B.apartment.rootDistance a b :=
    (hm _ _).trans (hapt a b)
  exact ⟨⟨R, fun t => hρ.isometry hapartment t⟩⟩

/-- Every nonempty finite invariant set supplies a fixed point common to the
finite chart action and all rational points preserving that set. -/
theorem exists_thetaFixedPoint_of_finite_invariant (hρ : IsThetaBuildingAction F θ B ρ)
    (Ω : Set B.ReducedBuilding) (hne : Ω.Nonempty) (hf : Ω.Finite)
    (hΩ : ∀ t, ρ t '' Ω = Ω) :
    ∃ x : B.ReducedBuilding, (∀ t, ρ t x = x) ∧
      ∀ g : rationalPoints H, (g • ·) '' Ω = Ω → g • x = x := by
  let R := thetaInvariantMetric hρ
  let : MetricSpace B.ReducedBuilding := R.1.metric
  let : CompleteSpace B.ReducedBuilding := R.1.complete
  let : IsIsometricSMul (rationalPoints H) B.ReducedBuilding := R.1.isometric
  obtain ⟨x, hx⟩ := boundedSetStabilizerFixedPoint B.ReducedBuilding
    R.1.nonpositivelyCurved (completeNPCGeodesic _ R.1.nonpositivelyCurved) Ω hne hf.isBounded
  exact ⟨x, fun t => hx ⟨ρ t, R.2 t⟩ (hΩ t), fun g hg => hx (IsometryEquiv.constSMul g) hg⟩

end Langlands.Geometry.Building.MaximalUnramified
