import Langlands.Representation.CuspidalInduction.KPChart
import Langlands.Geometry.Building.Link.Reduced
import Langlands.Geometry.Building.KPMoyPrasadDeeperNormalBasisProof

/-! Use the metric constructed from the root-coordinate norm on the
existing quotient. Both families retain their original values at every
point. The deeper normal basis includes nonreduced relative roots. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
namespace CuspidalInduction.RootMotion.KP
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology Filter Topology
attribute [local instance] affineSource pointTopology
universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {D : KPBuildingDatum G} (d : D.SatisfiesGroupAxioms)
    (pr : PrasadRationalStatement.{u})
    (L : Filtration D.base)
    (fil : L.Z.SatisfiesFiltrationAxioms) (double : L.Z.IsDoubleRootCommutatorFriendly)
    (op : L.Z.IsOpenFiltration)
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

def reducedChart : Actual.ChartData D.base :=
  letI := Link.Reduced.metric d
  chartData d pr (Link.Reduced.metric d) (Link.Reduced.atlas d).npc
    (Link.Reduced.atlas d).isometry L fil double op moyPrasadDeeperNormalBasis

theorem reducedChart_eq :
    let H := reducedChart d pr L fil double op
    H.metric = Link.Reduced.metric d ∧ H.Z = L.Z ∧
      Actual.weak H = L.J ∧ Actual.strict H = L.K :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem translated_levels (g : rationalPoints G) (a : D.base.Apartment) (r : ℝ≥0) :
    L.J (g • D.base.apartmentMap a) r =
      (L.Z.moyPrasad a r).map (MulAut.conj g).toMonoidHom ∧
    L.K (g • D.base.apartmentMap a) r =
      (L.Z.moyPrasadPlus a r).map (MulAut.conj g).toMonoidHom := by
  rw [← (L.move g _ r).eq_map,← (L.conjugate g _ r).eq_map,L.law,L.chart]
  exact ⟨rfl,rfl⟩

end CuspidalInduction.RootMotion.KP
