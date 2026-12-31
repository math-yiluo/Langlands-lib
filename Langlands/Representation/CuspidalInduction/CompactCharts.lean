import Langlands.Geometry.Building.KPZeroNormKernel
import Langlands.Representation.CuspidalInduction.CellClosure
import Langlands.Representation.CuspidalInduction.FiniteStar

/-! Centered charts can be chosen in a compact family. Only the
norm-kernel stabilizer is used to parametrize the charts. -/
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

include h

theorem compact_change (g : rationalPoints G) (o : D.Apartment)
    (p : D.ReducedBuilding) :
    ∃ k ∈ D.compactStabilizer (g • D.apartmentMap o),
      ∃ a : D.Apartment, k • (g • D.apartmentMap a) = p := by
  let x := g • D.apartmentMap o
  let A := g • D.apartmentImage
  have ha : x ∈ A := ⟨_,⟨o,rfl⟩,rfl⟩
  obtain ⟨B,hB,xb,pb⟩ := h.tr.common x p
  obtain ⟨k,hk,e,_⟩ := Connected.carries h.tr (show D.IsApartment A from ⟨g,rfl⟩) hB
    (show x ∈ A ∩ B from ⟨ha,xb⟩)
  rw [← e] at pb
  obtain ⟨_,⟨_,⟨a,rfl⟩,rfl⟩,eq⟩ := pb
  exact ⟨k,D.mem_compactStabilizer.mpr
    ⟨D.zeroDatum.zeroSubgroup_le_rationalCommonNormKernel hk.1,((Connected.belongs D).mp hk).2⟩,a,eq⟩

theorem compact_fixer (x : D.ReducedBuilding) :
    IsCompact (D.compactStabilizer x : Set (rationalPoints G)) := h.bounded x

theorem finite_point (x p : D.ReducedBuilding) :
    ((fun k : rationalPoints G => k • p) '' (D.compactStabilizer x : Set _)).Finite := by
  let _ : Smooth G.X.hom := D.isConnectedReductive.smooth
  let _ : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let _ := h.metric
  exact CutSpace.compact_orbit (compact_fixer h x) p
    (h.level.openStab p)

omit h in
theorem cell_image (L : List ℝ≥0) (p : D.ReducedBuilding) (k : rationalPoints G) :
    k • cell D L p = cell D L (k • p) := by
  ext q
  rw [Set.mem_smul_set_iff_inv_smul_mem,cell_action L k p (k⁻¹ • q),smul_inv_smul]

theorem finite_translates (L : List ℝ≥0) (x p : D.ReducedBuilding) :
    ((fun k : rationalPoints G => k • cell D L p) '' (D.compactStabilizer x : Set _)).Finite := by
  refine ((finite_point h x p).image (cell D L)).subset ?_
  rintro _ ⟨k,hk,rfl⟩
  exact ⟨_,⟨k,hk,rfl⟩,(cell_image L p k).symm⟩

end CuspidalInduction.RootMotion.Actual
