import Langlands.Geometry.Building.Admissible.IntegerMaps
import Langlands.Geometry.Building.MaximalUnramifiedRootDistance
import Langlands.Geometry.Metric.KPDefinitions
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The evaluation metric on admissible embeddings over the unramified field -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open IntegerValuationBuildingData

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]

/-- The product metric of KP §4.3.5 with the invariant root distance on the
reduced factor and a Euclidean distance on the central factor. -/
def IsEnlargedRootMetric (B : MaximalUnramified.BuildingData F H)
    [MetricSpace B.EnlargedBuilding] : Prop :=
  ∃ (n : ℕ) (coord : EnlargedCentral (MaximalUnramified.valuation F) H ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)),
    ∀ x y : B.EnlargedBuilding, dist x y =
      Real.sqrt ((B.invariantRootDistance x.1 y.1) ^ 2 + (dist (coord x.2) (coord y.2)) ^ 2)

end MaximalUnramified.BuildingData

/-- KP Lemma 14.5.6 and the metric assertions of Proposition 14.7.1 over
`K = F^ur`. The locus adapted to any given source point is closed and contains
the geodesics joining its points. The admissible maps carry a complete NPC
metric given by evaluating at any one source point. -/
def UnramifiedEmbeddingMetricStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (f : G ⟶ H), IsClosedSubgroup f →
    ∀ (B : MaximalUnramified.BuildingData F G) (B' : MaximalUnramified.BuildingData F H)
      (A : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
      (aG : A.toGrp ⟶ G), IsSplitComponent aG →
    ∀ [MetricSpace B'.EnlargedBuilding], MaximalUnramified.BuildingData.IsEnlargedRootMetric B' →
    (∀ x : B.EnlargedBuilding,
      let Y := {y : B'.EnlargedBuilding | IsAdaptedPair B B' f aG x y}
      IsClosed Y ∧ Metric.KP.ContainsGeodesics Y) ∧
    let E := {θ : B.EnlargedBuilding → B'.EnlargedBuilding // IsAdmissibleEnlargedMap B B' f θ}
    ∃ m : MetricSpace E,
      letI := m
      CompleteSpace E ∧ Metric.KP.IsNonpositivelyCurved E ∧
      ∀ (θ ψ : E) (x : B.EnlargedBuilding), dist θ ψ = dist (θ.val x) (ψ.val x)

end Langlands.Geometry.Building
