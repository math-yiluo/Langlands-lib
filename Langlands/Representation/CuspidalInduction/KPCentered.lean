import Langlands.Representation.CuspidalInduction.KPInclusions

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

variable (tr : Connected.Transport P) [MetricSpace P.ReducedBuilding]
    (iso : ∀ g, Isometry (P.translatedApartmentMap g))

include iso in
theorem apartment_iso : Isometry P.apartmentMap := by
  have eq : P.translatedApartmentMap 1 = P.apartmentMap := by
    funext a
    exact one_smul _ _
  rw [← eq]
  exact iso 1

include tr iso in
theorem centered_limit (x : P.ReducedBuilding) :
    ∃ (o : P.Apartment) (g : P.ReducedBuilding → rationalPoints G)
        (a : P.ReducedBuilding → P.Apartment),
      (∀ y, g y • P.apartmentMap o = x) ∧ (∀ y, g y • P.apartmentMap (a y) = y) ∧
      Tendsto a (𝓝 x) (𝓝 o) := by
  obtain ⟨f,o,hx⟩ := P.exists_smul_apartmentMap x
  let A := f • P.apartmentImage
  have inA : x ∈ A := ⟨_,⟨o,rfl⟩,hx⟩
  have cent (y : P.ReducedBuilding) : ∃ (g : rationalPoints G) (a : P.Apartment),
      g • P.apartmentMap o = x ∧ g • P.apartmentMap a = y := by
    obtain ⟨B,hB,xb,yb⟩ := tr.common x y
    obtain ⟨q,_,e,fix⟩ := Connected.carries tr (show P.IsApartment A from ⟨f,rfl⟩) hB
      (show x ∈ A ∩ B from ⟨inA,xb⟩)
    rw [← e] at yb
    obtain ⟨_,⟨_,⟨a,rfl⟩,rfl⟩,eq⟩ := yb
    exact ⟨q*f,a,by rw [mul_smul,hx,fix _ ⟨inA,xb⟩],by rw [mul_smul]; exact eq⟩
  choose g a first last using cent
  refine ⟨o,g,a,first,last,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds x hε] with y hy
  have eq : dist (g y • P.apartmentMap (a y)) (g y • P.apartmentMap o) =
      dist (a y) o := (iso (g y)).dist_eq _ _
  rw [last,first] at eq
  exact eq ▸ (show dist y x < ε from hy)

namespace Filtration
variable (B : Filtration P) (A : RootData B.Z)
include tr iso A

theorem nearby (p : P.ReducedBuilding × ℝ≥0) :
    ∀ᶠ q in 𝓝 p, B.K p.1 p.2 ≤ B.K q.1 q.2 ∧
      B.K q.1 q.2 ≤ MulAction.stabilizer (rationalPoints G) p.1 := by
  obtain ⟨o,g,a,first,last,lim⟩ := centered_limit tr iso p.1
  have inChart : Tendsto (fun q : P.ReducedBuilding × ℝ≥0 => (a q.1,q.2))
      (𝓝 p) (𝓝 (o,p.2)) :=
    (lim.comp (continuous_fst.tendsto p)).prodMk_nhds (continuous_snd.tendsto p)
  filter_upwards [inChart.eventually (B.chart_lower (o,p.2)),
    (lim.comp (continuous_fst.tendsto p)).eventually (face_near A o)] with q sub face
  have K := B.lift_le (g q.1) (x := o) (y := a q.1) (s := p.2) (t := q.2) sub
  have L := B.lift_fixes tr (g q.1) (x := o) (y := a q.1) q.2 face
  rw [first,last] at K L
  exact ⟨K,L⟩

theorem across (x : P.ReducedBuilding) (s t : ℝ≥0) (lt : s < t) :
    ∀ᶠ y in 𝓝 x, B.K y t ≤ B.K x s ∧
      B.K x s ≤ MulAction.stabilizer (rationalPoints G) y := by
  obtain ⟨o,g,a,first,last,lim⟩ := centered_limit tr iso x
  have pair : Tendsto (fun y : P.ReducedBuilding => (y,s)) (𝓝 x) (𝓝 (x,s)) :=
    (continuous_id.prodMk continuous_const).tendsto x
  filter_upwards [lim.eventually (B.chart_upper o lt),pair.eventually (B.nearby tr iso A (x,s))]
    with y upper lower
  have K := B.lift_le (g y) (x := a y) (y := o) (s := t) (t := s) upper
  rw [first,last] at K
  exact ⟨K,lower.1.trans (B.fixes tr y s)⟩

end Filtration

end CuspidalInduction.RootMotion.KP
