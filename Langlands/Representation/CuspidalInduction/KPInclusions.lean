import Langlands.Representation.CuspidalInduction.KPFiltration
import Langlands.Geometry.Building.FacetClosureLipschitz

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
    {P : ParahoricBuildingData G}
open ValuationBuildingData AffineRootSystem
attribute [local instance] metricRootFintype RootTranslationMetric.normedAddCommGroup
  RootTranslationMetric.normedSpace RootTranslationMetric.innerProductSpace
  apartmentMetricSpace apartmentNormedAddTorsor RootTranslationMetric.finiteDimensional

namespace Filtration
variable (B : Filtration P)

theorem delta (x : P.Apartment) (a : relativeRoots P.i) :
    Tendsto (fun y : P.Apartment => rootForm P.i a (y -ᵥ x)) (𝓝 x) (𝓝 0) := by
  have c : Continuous (fun y : P.Apartment => rootForm P.i a (y -ᵥ x)) :=
    (rootForm P.i a).continuous_of_finiteDimensional.comp (continuous_id.vsub continuous_const)
  simpa only [vsub_self,map_zero] using c.tendsto x

theorem chart_lower (p : P.Apartment × ℝ≥0) :
    ∀ᶠ q in 𝓝 p, B.Z.moyPrasadPlus p.1 p.2 ≤ B.Z.moyPrasadPlus q.1 q.2 := by
  let U := fun x (a : relativeRoots P.i) => P.apartment.filtration x a.val
  apply nearby_strict_of_root_shift B.Z.moyPrasad B.Z.moyPrasadPlus B.Z.image U
    (fun x y a => rootForm P.i a (y -ᵥ x)) (kp_weak B.Z) B.Z.image_antitone
    (fun x a => P.apartment.filtration_antitone x a.val)
    (fun x y a r => shift (P := P) a r x y) (delta (P := P))
  · intro x r
    obtain ⟨s,lt,e⟩ := B.right (P.apartmentMap x) r
    refine ⟨s,lt,?_⟩
    rw [← B.chart,← B.law]
    exact e s lt le_rfl
  exact fun _ _ _ lt => le_iSup₂_of_le _ lt le_rfl

theorem chart_upper (x : P.Apartment) {s t : ℝ≥0} (gap : s < t) :
    ∀ᶠ y in 𝓝 x, B.Z.moyPrasadPlus y t ≤ B.Z.moyPrasadPlus x s := by
  obtain ⟨u,hu,ht⟩ := exists_between gap
  have near : ∀ᶠ y in 𝓝 x, ∀ a : relativeRoots P.i, (u:ℝ) < (t:ℝ) - rootForm P.i a (y -ᵥ x) := by
    apply eventually_all.mpr
    intro a
    have lim : Tendsto (fun y => (t:ℝ) - rootForm P.i a (y -ᵥ x)) (𝓝 x) (𝓝 ((t:ℝ)-0)) :=
      tendsto_const_nhds.sub (delta (P := P) x a)
    exact lim.eventually_const_lt (by simpa only [sub_zero] using NNReal.coe_lt_coe.mpr ht)
  filter_upwards [near] with y hy
  refine (B.Z.moyPrasadPlus_le y t).trans (le_trans ?_
    (show B.Z.moyPrasad x u ≤ B.Z.moyPrasadPlus x s from le_iSup₂_of_le _ hu le_rfl))
  rw [kp_weak,kp_weak]
  apply sup_le_sup (B.Z.image_antitone ht.le)
  apply iSup_mono
  intro a
  change P.filtration y a.val t ≤ P.filtration x a.val u
  rw [shift (P := P) a t x y]
  exact P.apartment.filtration_antitone x a.val (hy a).le

theorem face_near {Z : P.CentralizerFiltration} (ap : RootData Z) (x : P.Apartment) :
    ∀ᶠ y in 𝓝 x, P.parahoricAt y ≤ P.parahoricAt x := by
  have roots := ap.apartment.isAffineRootSystem_affineRoots
  filter_upwards [eventually_mem_facetClosure roots.finite_bounded_at x] with y hy
  exact parahoric_face ap hy

end Filtration

end CuspidalInduction.RootMotion.KP
