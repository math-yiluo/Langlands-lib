import Langlands.Representation.CuspidalInduction.MinimalDirection
import Langlands.Geometry.Building.IwahoriWeylStatement
import Langlands.Geometry.Building.AffineWeylFacetFixing
import Langlands.BruhatTits.IntegralModels.DepthZeroInduction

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

variable (iw : IwasawaDecompositionStatement.{u})
    (generic : GenericMinimalParabolicStatement.{u})
    (conj : MinimalParabolicConjugacyStatement.{u})
    (contains : ParabolicContainsMinimalStatement.{u})

include h iw

theorem oriented_chart (ν : cocharacterLattice D.S)
    (gen : IsGenericCocharacter D.i ν) (p : D.ReducedBuilding) :
    ∃ u ∈ dynamicPoints D ν, ∃ x : D.Apartment, u • D.apartmentMap x = p := by
  obtain ⟨g,y,rfl⟩ := D.exists_smul_apartmentMap p
  have ha := h.data.apartment
  have roots := ha.isAffineRootSystem_affineRoots.isLocallyFiniteReflectionArrangement
  obtain ⟨c,hc,hy⟩ := roots.exists_regularPoint_closure y
  have chamber : AffineRootSystem.IsChamber D.affineRoots
      (facet D.affineRoots c) := ⟨c,hc,rfl⟩
  obtain ⟨u,hu,n,b,hb,rfl⟩ := iw F G D
    BruhatTits.IntegralModels.henselianLocalRing_integer inferInstance ha _ ν chamber gen g
  have le : D.parahoric (facet D.affineRoots c) ≤ D.parahoricAt c :=
    sup_le_sup le_rfl (D.apartment.sharpFixer_anti
      (Set.singleton_subset_iff.2 (mem_facet_self D.affineRoots c)))
  have fix : b • D.apartmentMap y = D.apartmentMap y := by
    have h' := parahoric_face h.data hy (le hb)
    rw [← h.tr.standard] at h'
    exact ((Connected.belongs D).mp h').2
  have un := standardUnipotent_le_dynamicUnipotent D.i ν (isStandardCocharacter_empty_self D.i ν)
    (Over.mk (𝟙 _)) hu
  refine ⟨u, Dynamic.unipotent_le_parabolic _ _ un, n • y, ?_⟩
  rw [mul_smul,fix,mul_smul,D.normalizer_smul_apartmentMap]

omit h iw in
theorem absorb_minimal {A : Type*} [Group A] {M Q : Subgroup A}
    {g u : A} (hg : M ≤ Q.comap (MulAut.conj g).toMonoidHom) (hu : u ∈ M) :
    M ≤ Q.comap (MulAut.conj (g*u)).toMonoidHom := by
  intro z hz
  have a := hg (mul_mem (mul_mem hu hz) (inv_mem hu))
  change g * (u * z * u⁻¹) * g⁻¹ ∈ Q at a
  change g*u*z*(g*u)⁻¹ ∈ Q
  simpa only [mul_inv_rev,mul_assoc] using a

include generic conj contains in
theorem parabolic_direction (p : D.ReducedBuilding)
    {P : GroupScheme (Spec (CommRingCat.of F))} (i : P ⟶ G) (hi : IsParabolicSubgroup i) :
    InDirection D p (rationalPoints.map i).range := by
  have : Smooth G.X.hom := D.isConnectedReductive.smooth
  obtain ⟨ν,gen⟩ := D.isMaximalSplitTorus.isSplitSubtorus.1.exists_genericCocharacter D.i
  obtain ⟨g,hg⟩ := contains_minimal generic conj contains D ν gen i hi
  obtain ⟨u,hu,x,e⟩ := oriented_chart h iw ν gen (g⁻¹ • p)
  have sub := absorb_minimal hg hu
  obtain ⟨pos,mid⟩ := direction_le D ν
  exact ⟨g*u,x,RootMotion.step D ν,by rw [mul_smul,e,smul_inv_smul],pos.trans sub,mid.trans sub⟩

end CuspidalInduction.RootMotion.Actual
