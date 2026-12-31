import Langlands.Representation.CuspidalInduction.ActualArc


/-! Chart formula for the line function used in the subdivision
and ray arguments. Only its restriction to [0,1] is canonical. -/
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

def line (x z : D.ReducedBuilding) (t : ℝ) : D.ReducedBuilding :=
  let c := Classical.choice (pair h x z)
  c.g • D.apartmentMap (AffineMap.lineMap c.a c.b t)

theorem formula (k : rationalPoints G) (a b : D.Apartment)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    line h (k • D.apartmentMap a) (k • D.apartmentMap b) t =
      k • D.apartmentMap (AffineMap.lineMap a b t) := by
  let c := Classical.choice (pair h (k • D.apartmentMap a) (k • D.apartmentMap b))
  exact interpolation h c.g k c.a c.b a b c.fst c.snd ht

theorem line_smul (k : rationalPoints G) (x z : D.ReducedBuilding)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    line h (k • x) (k • z) t = k • line h x z t := by
  obtain ⟨⟨g,a,b,rfl,rfl⟩⟩ := pair h x z
  rw [← mul_smul,← mul_smul,formula h _ _ _ _ ht,formula h _ _ _ _ ht,mul_smul]

theorem seg_line : seg D = alongSegment (line h) := by
  funext x z
  obtain ⟨⟨g,a,b,rfl,rfl⟩⟩ := pair h x z
  ext y
  constructor
  · intro hy
    obtain ⟨t,ht,rfl⟩ := straight h g a b y hy
    exact ⟨t,ht,formula h g a b t ht⟩
  rintro ⟨t,ht,rfl⟩
  exact ⟨g,a,b,t,ht,rfl,rfl,formula h g a b t ht⟩

end CuspidalInduction.RootMotion.Actual
