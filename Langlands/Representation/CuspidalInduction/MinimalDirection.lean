import Langlands.Representation.CuspidalInduction.ParabolicShift
import Langlands.GroupScheme.Rational.MinimalParabolicConjugacyReduction
import Langlands.GroupScheme.Rational.EndpointReductions

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise NNReal ValuativeRel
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

def dynamicPoints (D : ParahoricBuildingData G) (ν : cocharacterLattice D.S) :
    Subgroup (rationalPoints G) :=
  (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.i)).carrier (Over.mk (𝟙 _))

theorem step_signs (D : ParahoricBuildingData G) (ν : cocharacterLattice D.S) :
    Signs (P := D) (RootMotion.step D ν) ν := by
  intro a
  rw [step_form]
  norm_cast

theorem direction_le (D : ParahoricBuildingData G) (ν : cocharacterLattice D.S) :
    positive D.i (RootMotion.step D ν) ≤ dynamicPoints D ν ∧
    middle D.i (RootMotion.step D ν) ≤ dynamicPoints D ν := by
  have s := step_signs D ν
  exact ⟨(radical_le (P := D) (v := RootMotion.step D ν) (m := ν)
    (fun a => (s a).1.mpr)).trans (Dynamic.unipotent_le_parabolic _ _),
    s.levi.trans (Dynamic.centralizer_le_parabolic _ _)⟩

theorem contains_minimal (generic : GenericMinimalParabolicStatement.{u})
    (conj : MinimalParabolicConjugacyStatement.{u})
    (contains : ParabolicContainsMinimalStatement.{u})
    (D : ParahoricBuildingData G) (ν : cocharacterLattice D.S)
    (gen : IsGenericCocharacter D.i ν)
    {P : GroupScheme (Spec (CommRingCat.of F))} (i : P ⟶ G) (hi : IsParabolicSubgroup i) :
    ∃ g : rationalPoints G, dynamicPoints D ν ≤
      (rationalPoints.map i).range.comap (MulAut.conj g).toMonoidHom := by
  have hG := D.isConnectedReductive
  have hM := generic F G hG D.S D.i D.isMaximalSplitTorus ν gen
  obtain ⟨a,ha⟩ := exists_conjugate_containing_minimal_of_statements conj contains hG hM
    (show IsParabolicFunctor (SubgroupFunctor.range i) from ⟨P,i,hi,rfl⟩)
  refine ⟨a⁻¹,?_⟩
  intro z hz
  have e := ha (Over.mk (𝟙 (Spec (CommRingCat.of F)))) hz
  change z ≫ (G.innerIso a).inv.hom.hom ∈
    (SubgroupFunctor.range i).carrier (Over.mk (𝟙 _)) at e
  rw [← innerIso_inv_hom,comp_innerIso_hom,constantPoint_self] at e
  obtain ⟨b,hb⟩ := SubgroupFunctor.mem_range.mp e
  exact ⟨b,hb⟩

end CuspidalInduction.RootMotion.Actual
