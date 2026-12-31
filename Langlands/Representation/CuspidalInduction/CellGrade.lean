import Langlands.Representation.CuspidalInduction.CutCells
import Langlands.Representation.CuspidalInduction.SignRank

/-! The dimension of a depth cell can be read in any translated
apartment containing its point, with the same value for every chart. -/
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
    {D : ParahoricBuildingData G} (h : ChartData D)
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

def grade (D : ParahoricBuildingData G) (L : List ℝ≥0) (p : D.ReducedBuilding) : ℕ :=
  CutSpace.rank (cuts D L) (D.exists_smul_apartmentMap p).choose_spec.choose

theorem grade_bound (L : List ℝ≥0) (p : D.ReducedBuilding) :
    grade D L p ≤ Module.finrank ℝ (TranslationSpace D.i) :=
  CutSpace.rank_le _ _

variable {L : List ℝ≥0} (hz : 0 ∈ L)
include h hz

theorem grade_chart (g : rationalPoints G) (a : D.Apartment) :
    grade D L (g • D.apartmentMap a) = CutSpace.rank (cuts D L) a := by
  have ex := D.exists_smul_apartmentMap (g • D.apartmentMap a)
  obtain ⟨n,e,_⟩ := transition h hz g ex.choose a ex.choose_spec.choose
    ex.choose_spec.choose_spec.symm
  change CutSpace.rank (cuts D L) ex.choose_spec.choose = _
  rw [← e]
  exact CutSpace.rank_map _ (cut_normalizer L n) a

theorem grade_action (g : rationalPoints G) (p : D.ReducedBuilding) :
    grade D L (g • p) = grade D L p := by
  obtain ⟨k,a,rfl⟩ := D.exists_smul_apartmentMap p
  rw [← mul_smul,grade_chart h hz,grade_chart h hz]

theorem grade_same {p q : D.ReducedBuilding} (hq : q ∈ cell D L p) :
    grade D L q = grade D L p := by
  obtain ⟨g,a,b,rfl,rfl,rel⟩ := hq
  rw [grade_chart h hz,grade_chart h hz,CutSpace.rank,CutSpace.rank,
    facet_eq_of_mem (show b ∈ facet (cuts D L) a from rel)]

theorem cell_vertex (p : D.ReducedBuilding) (hp : grade D L p = 0) :
    (cell D L p).Subsingleton := by
  obtain ⟨g,a,rfl⟩ := D.exists_smul_apartmentMap p
  rw [grade_chart h hz] at hp
  rw [cell_chart h hz]
  exact (CutSpace.vertex hp).image _

end CuspidalInduction.RootMotion.Actual
