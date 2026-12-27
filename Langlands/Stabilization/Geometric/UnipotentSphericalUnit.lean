import Langlands.Stabilization.Geometric.UnipotentUnitIntegral
import Langlands.Stabilization.Geometric.Descent.UnipotentLevelTest

/-! # Spherical units with central character on unipotent points -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula.Ordinary.RationalTest
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open Descent

attribute [local instance] Component.pointTopology component_affine component_finiteType
  component_group component_hausdorff component_locallyCompact

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {V W : Finset (Place F)}

namespace PlaceProjection

/-- The image of a level under the identification with the chosen local component. -/
def localLevel {i : G.Index} (K : Levels (G.component i).G) (v : Place F) :
    Subgroup ((G.localGroup v).component ((G.localization v).index i)).points :=
  (K v).map ((G.localization v).component i).fromPlacePoints

private theorem level_at_finite {i : G.Index} (K : Levels (G.component i).G)
    (hk : HyperspecialOutside V K) (q : FinitePlace F) (hq : Sum.inr q ∉ V) :
    let C := (G.localGroup (.inr q)).component ((G.localization (.inr q)).index i)
    let L := localLevel (G := G) (i := i) K (.inr q)
    IsOpen (L : Set C.points) ∧ IsCompact (L : Set C.points) ∧
      ∀ (x z : C.points), C.Unipotent x → z ∈ Subgroup.center C.points → z * x ∈ L → x ∈ L := by
  let C := (G.localGroup (.inr q)).component ((G.localization (.inr q)).index i)
  let e := ((G.localization (.inr q)).component i).placeHomeomorph
  let L := localLevel (G := G) (i := i) K (.inr q)
  have hm := (hk q hq).maximalCompact
  have ho := (hk q hq).isOpen
  have hc : IsCompact (L : Set C.points) := hm.1.image e.symm.continuous
  have hmax (D : Subgroup C.points) (hd : IsCompact (D : Set C.points)) (hl : L ≤ D) : D = L := by
    have he := hm.2 (D.map e.toMonoidHom) (hd.image e.continuous) (by
      intro a ha
      exact ⟨e.symm a,hl ⟨a,ha,rfl⟩,e.apply_symm_apply a⟩)
    exact le_antisymm (fun a ha => ⟨e a,he ▸ (show e a ∈ D.map e.toMonoidHom from ⟨a,ha,rfl⟩),
      e.symm_apply_apply a⟩) hl
  refine ⟨e.symm.toHomeomorph.isOpenMap _ ho,hc,?_⟩
  intro x z hx hz hzK
  obtain ⟨U,hu,hxu⟩ := (unipotentBounded (F := F)).1 q C x hx
  have hzx : Commute z x := (Subgroup.mem_center_iff.mp hz x).symm
  have he : Commute (z * x) x⁻¹ := (Commute.mul_left hzx (Commute.refl x)).inv_right
  obtain ⟨D,hd,hzd⟩ := compact_subgroup_mul he hc hu hzK (U.inv_mem hxu)
  rw [mul_inv_cancel_right] at hzd
  exact (L.mul_mem_cancel_left (mem_maximalCompact_of_central hz hd hzd hc hmax)).mp hzK

/-- Ordinary normalization on the compact subgroup and support on its central translates. -/
def SphericalUnit (Z : GlobalCentralTorus G) (W : Finset (Place F))
    (K : ∀ i, Levels (G.component i).G) (t : G.Points W → ℂ) : Prop :=
  ∀ (i : G.Index) (x : Points i W),
    ((∀ v : W, x v ∈ localLevel (G := G) (i := i) (K i) v.val) → t ⟨G.indices W i,x⟩ = 1) ∧
    (t ⟨G.indices W i,x⟩ ≠ 0 → ∃ z : Z.Points W, ∀ v : W,
      Z.embedAt W (G.indices W i) z v * x v ∈ localLevel (G := G) (i := i) (K i) v.val)

theorem SphericalUnit.unitValues {K : ∀ i, Levels (G.component i).G} {t : G.Points W → ℂ}
    (ht : SphericalUnit Z W K t) (hv : ∀ w, Sum.inl w ∈ V) (hw : ∀ v : W, v.val ∉ V)
    (hk : ∀ i, HyperspecialOutside V (K i)) : UnitValues G W t := by
  intro i
  let C (v : W) := (G.localGroup v.val).component (G.indices W i v)
  let L (v : W) : Subgroup (C v).points := localLevel (G := G) (i := i) (K i) v.val
  have h (v : W) : IsOpen (L v : Set (C v).points) ∧ IsCompact (L v : Set (C v).points) ∧
      ∀ (x z : (C v).points), (C v).Unipotent x → z ∈ Subgroup.center (C v).points →
        z * x ∈ L v → x ∈ L v := by
    rcases v with ⟨w|q,hq⟩
    · exact (hw ⟨_,hq⟩ (hv w)).elim
    · exact level_at_finite (G := G) (i := i) (K i) (hk i) q (hw ⟨_,hq⟩)
  refine ⟨L,fun v => ⟨(h v).1,(h v).2.1⟩,fun x hx => ?_⟩
  by_cases hxK : ∀ v : W, x v ∈ L v
  · rw [(ht i x).1 hxK, Set.indicator_of_mem (show x ∈ Set.univ.pi (fun v =>
      (L v : Set (C v).points)) from fun v _ => hxK v)]
  · have hn : x ∉ Set.univ.pi (fun v => (L v : Set (C v).points)) :=
      fun he => hxK (fun v => he v (Set.mem_univ _))
    rw [Set.indicator_of_notMem hn]
    by_contra hne
    obtain ⟨z,hz⟩ := (ht i x).2 hne
    exact hxK (fun v => (h v).2.2 _ _ (hx v)
      (Subgroup.mem_center_iff.mpr fun b =>
        (commute_of_mem_center ((Z.localTorus v.val).central (G.indices W i v) _ (z v)) b).eq.symm)
      (hz v))

end PlaceProjection

namespace CoefficientSystem.Resolved.HeckeRealization

variable [DecidableEq (Place F)] {C : CoefficientSystem.{u,v,w,r} F} {X : C.Resolved}
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} {Y : A.Enlargement S}

/-- The unit for the original hyperspecial levels works simultaneously for all
the restriction labels of an enlarged Hecke case. -/
theorem nonzero_unit (M : X.HeckeRealization) (ha : A ∈ X.cases) (hy : Y.atLevel ∈ X.cases)
    (hc : ConjugacyMeasureStatement.{u}) (hf : A.G.FiniteLocalUnipotent)
    (P : UnipotentSeries.Pair Y) (t : Y.P.tests)
    (ht : PlaceProjection.SphericalUnit A.Z (S \ A.V) P.P.K t.val) :
    ∀ b, Y.P.orbital (P.R.added b) t ≠ 0 :=
  P.R.orbital_ne_zero hc hf (M.approximatesSmooth hy) (M.smooth_support hy)
    (fun f => (M.smooth_support ha f).1)
    (ht.unitValues A.T.arch (fun v => (Finset.mem_sdiff.mp v.property).2) P.P.good)

end CoefficientSystem.Resolved.HeckeRealization
end Langlands.Stabilization.Geometric
