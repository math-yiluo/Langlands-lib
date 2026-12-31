import Langlands.Representation.CuspidalInduction.WeakShift
import Langlands.Representation.CuspidalInduction.KPCentered
import Langlands.Representation.CuspidalInduction.OnRay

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

variable {r : ℝ≥0}

theorem shift_apartment (x : D.Apartment) (hr : 0 < r)
    (v : TranslationSpace D.i) (P : Subgroup (rationalPoints G))
    (hp : positive D.i v ≤ P) (hm : middle D.i v ≤ P) :
    letI := h.metric
    h.level.Shift (D.apartmentMap x) r P := by
  let _ := h.metric
  have lim : Tendsto (fun t : ℝ => t • v +ᵥ x) (𝓝[>] 0) (𝓝 x) := by
    have c : Continuous (fun t : ℝ => t • v +ᵥ x) := by fun_prop
    simpa only [zero_smul,zero_vadd] using (c.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have iso : Isometry D.apartmentMap := KP.apartment_iso h.iso
  apply h.level.shift_of_direction (Q := positive D.i (-v)) hr
    ((iso.continuous.tendsto x).comp lim) hp hm
  · filter_upwards [eventually_mem_nhdsWithin] with t ht
    let y := t • v +ᵥ x
    have back := step_strict h.data r y (-v) (show 0 < t from ht)
    rw [show t • (-v) +ᵥ y = x by
      unfold y
      rw [smul_neg,vadd_vadd,neg_add_cancel,zero_vadd]] at back
    change positive D.i (-v) ⊓ weak h (D.apartmentMap y) r ≤ strict h (D.apartmentMap x) r
    rw [weak_chart,chart]
    exact back
  apply Eventually.of_forall
  intro t
  simp only [Function.comp_apply, h.law]
  exact (positive_order h.data (t • v +ᵥ x) r hr v).reverse

def InDirection (D : ParahoricBuildingData G) (p : D.ReducedBuilding)
    (P : Subgroup (rationalPoints G)) : Prop :=
  ∃ (g : rationalPoints G) (x : D.Apartment) (v : TranslationSpace D.i),
    g • D.apartmentMap x = p ∧
    positive D.i v ≤ P.comap (MulAut.conj g).toMonoidHom ∧
    middle D.i v ≤ P.comap (MulAut.conj g).toMonoidHom

theorem parabolic_shift {p : D.ReducedBuilding} {P : Subgroup (rationalPoints G)}
    (dir : InDirection D p P) (hr : 0 < r) :
    letI := h.metric
    h.level.Shift p r P := by
  let _ := h.metric
  obtain ⟨g,x,v,rfl,hp,hm⟩ := dir
  obtain ⟨y,prod⟩ := shift_apartment h x hr v _ hp hm
  refine ⟨g • y,?_⟩
  rw [← (h.move g y r).eq_map]
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := prod u hu
  let f := (MulAut.conj g).toMonoidHom
  exact ⟨f a,⟨(h.move g _ r a).mp ha.1,ha.2⟩,f b,(h.level.conj g _ r b).mp hb,
    (map_mul f a b).symm⟩

end CuspidalInduction.RootMotion.Actual
