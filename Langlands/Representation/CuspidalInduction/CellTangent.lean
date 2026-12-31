import Mathlib.Algebra.Module.Submodule.Union
import Langlands.Representation.CuspidalInduction.CutGerms
import Langlands.Representation.CuspidalInduction.GermMove

/-! A generic tangent to the affine span of a sign cell detects
exactly the relative roots that vanish on the whole span. -/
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

open Langlands.GroupScheme.RealTorusSpace

def General (D : ParahoricBuildingData G) (S : Submodule ℝ (TranslationSpace D.i))
    (v : TranslationSpace D.i) : Prop :=
  v ∈ S ∧ ∀ w ∈ S, parallel (P := D) v w

variable {L : List ℝ≥0} {a b : D.Apartment} {v : TranslationSpace D.i}

include h in
theorem tangent (hv : v ∈ vectorSpan ℝ (facet (cuts D L) a)) :
    ∀ᶠ t : ℝ in 𝓝 0, t • v +ᵥ a ∈ facet (cuts D L) a := by
  have cont : Continuous (fun t : ℝ => t • v +ᵥ a) :=
    ((continuous_id (X := ℝ)).smul (continuous_const (y := v))).vadd (continuous_const (y := a))
  have lim : Tendsto (fun t : ℝ => t • v +ᵥ a) (𝓝 0) (𝓝 a) := by
    simpa only [zero_smul,zero_vadd] using cont.tendsto 0
  filter_upwards [lim.eventually (cut_near h L a)] with t ht
  intro ψ hψ
  rcases ht ψ hψ with z|eq
  · have vanish := LinearMap.mem_ker.mp (CutSpace.span_wall ψ hψ (sign_eq_zero_iff.mp z) hv)
    rw [AffineMap.map_vadd,map_smul,vanish,smul_zero,zero_vadd]
  exact eq

theorem plane_direction (gen : General D (vectorSpan ℝ (facet (cuts D L) a)) v)
    (hb : b ∈ affineSpan ℝ (facet (cuts D L) a)) :
    parallel (P := D) v (b -ᵥ a) := by
  apply gen.2
  rw [← direction_affineSpan]
  exact AffineSubspace.vsub_mem_direction hb (subset_affineSpan ℝ _ (mem_facet_self _ _))

theorem exists_general (D : ParahoricBuildingData G) (S : Submodule ℝ (TranslationSpace D.i)) :
    ∃ v, General D S v := by
  let I := {a : relativeRoots D.i // ∃ w ∈ S, rootForm D.i a w ≠ 0}
  let p := fun a : I => LinearMap.ker ((rootForm D.i a.val).comp S.subtype)
  have proper (a : I) : p a ≠ ⊤ := by
    obtain ⟨w,hw,ne⟩ := a.property
    intro e
    have m : (⟨w,hw⟩ : S) ∈ p a := by rw [e]; trivial
    exact ne (LinearMap.mem_ker.mp m)
  obtain ⟨v,hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p proper
  refine ⟨v.val,v.property,fun w hw a eq => ?_⟩
  by_contra ne
  exact hv ⟨a,w,hw,ne⟩ (LinearMap.mem_ker.mpr eq)

theorem general_transform {S : Submodule ℝ (TranslationSpace D.i)}
    (gen : General D S v) (n : normalizerPoints D.i) :
    General D (S.map (translationAction D.i n).toLinearMap) (translationAction D.i n v) := by
  refine ⟨⟨v,gen.1,rfl⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩ a ha
  let b : relativeRoots D.i :=
    ⟨weylAction D.i n⁻¹ a.val,weylAction_mapsTo_relativeRoots D.i n⁻¹ a.property⟩
  have e (z : TranslationSpace D.i) :
      rootForm D.i a (translationAction D.i n z) = rootForm D.i b z := by
    have t := pairing D.i n⁻¹ (translationAction D.i n z) a
    rw [← LinearEquiv.mul_apply,← map_mul,inv_mul_cancel,map_one,LinearEquiv.coe_one,id] at t
    exact t.symm
  exact (e w).trans (gen.2 w hw b ((e v).symm.trans ha))

end CuspidalInduction.RootMotion.Actual
