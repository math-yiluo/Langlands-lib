import Langlands.Representation.CuspidalInduction.ChartApplication
import Langlands.Representation.CuspidalInduction.FacetFix
import Langlands.Representation.CuspidalInduction.Walk
import Langlands.Representation.CuspidalInduction.FiniteStar
import Langlands.Representation.CuspidalInduction.RankCompare
import Langlands.Geometry.Building.ValuationBuildingApartmentCharts
import Langlands.Geometry.Building.AffineChamberSeparation
import Langlands.Geometry.Metric.KPGeodesicUniquenessProof

/-! A single metric and weak chart law, prior to any coefficient field or
representation. The geometric conditions are kept explicit for application
to the rational building. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal
namespace CuspidalInduction.RootMotion.Actual
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : ParahoricBuildingData G}
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional


structure ChartData (D : ParahoricBuildingData G) where
  Z : D.CentralizerFiltration
  data : RootData Z
  blocks : BlocksOrdered D
  tr : Connected.Transport D
  metric : MetricSpace D.ReducedBuilding
  npc : letI := metric
        Langlands.Geometry.Metric.KP.IsNonpositivelyCurved D.ReducedBuilding
  iso : letI := metric
        ∀ g, Isometry (D.translatedApartmentMap g)
  level : letI := metric
          DepthGeometry (rationalPoints G) D.ReducedBuilding
  law : ∀ a r, level.J (D.apartmentMap a) r = Z.moyPrasad a r
  move : ∀ g p r, MovesGroup g (level.J p r) (level.J (g • p) r)
  bounded : ∀ p, IsCompact (D.compactStabilizer p : Set (rationalPoints G))

variable (h : ChartData D)
abbrev Z := h.Z
abbrev weak := letI := h.metric; h.level.J
abbrev strict := letI := h.metric; h.level.K
theorem weak_chart (a : D.Apartment) (r : ℝ≥0) :
    weak h (D.apartmentMap a) r = (Z h).moyPrasad a r := h.law a r

theorem chart (a : D.Apartment) (r : ℝ≥0) :
    strict h (D.apartmentMap a) r = (Z h).moyPrasadPlus a r :=
  letI := h.metric; strict_chart h.level h.law a r

theorem weak_conjugate (g : rationalPoints G) (x : D.ReducedBuilding) (r : ℝ≥0) :
    MovesGroup g (weak h x r) (weak h (g • x) r) := h.move g x r

theorem conjugate (g : rationalPoints G) (x : D.ReducedBuilding) (r : ℝ≥0) :
    MovesGroup g (strict h x r) (strict h (g • x) r) := letI := h.metric; h.level.conj g x r

theorem chart_iso (g : rationalPoints G) :
    letI := h.metric
    Isometry (D.translatedApartmentMap g) := h.iso g

structure Endpoints (D : ParahoricBuildingData G) (x z : D.ReducedBuilding) where
  g : rationalPoints G
  a : D.Apartment
  b : D.Apartment
  fst : g • D.apartmentMap a = x
  snd : g • D.apartmentMap b = z

include h in
theorem pair (x z : D.ReducedBuilding) : Nonempty (Endpoints D x z) := by
  obtain ⟨_,⟨g,rfl⟩,⟨_,⟨a,rfl⟩,e⟩,⟨_,⟨b,rfl⟩,f⟩⟩ := h.tr.common x z
  exact ⟨g,a,b,e,f⟩

theorem action_dist (k : rationalPoints G) (p q : D.ReducedBuilding) :
    letI := h.metric
    dist (k • p) (k • q) = dist p q := by
  let _ := h.metric
  obtain ⟨⟨g,a,b,rfl,rfl⟩⟩ := pair h p q
  rw [← mul_smul,← mul_smul]
  exact ((chart_iso h (k*g)).dist_eq a b).trans ((chart_iso h g).dist_eq a b).symm

end CuspidalInduction.RootMotion.Actual
