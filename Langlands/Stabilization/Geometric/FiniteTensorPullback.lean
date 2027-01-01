import Langlands.Stabilization.Geometric.MeasuredGeneratorTransport
import Langlands.Stabilization.Geometric.UnramifiedQuotientClasses

/-! # Pullback of finite Hecke tests along central extensions -/

noncomputable section
open Langlands.Global Langlands.TraceFormula.Ordinary.RationalTest Set Topology
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Langlands.Stabilization.Geometric

open OrbitalLift PlaceProjection
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact place_locallyCompact component_secondCountable place_secondCountable

variable {F : Type} [Field F] [NumberField F] {H G Q : GlobalKGroup F}
    {V W : Finset (Place F)} {Y : GlobalCentralTorus H} {Z : GlobalCentralTorus G}

namespace GlobalCentralExtension

variable (q : GlobalCentralExtension H G)

theorem projectPoint_surjective : Function.Surjective (q.projectPoint (W := W)) := by
  rintro ⟨j,y⟩
  choose i hi using fun v : W => (q.localExtension v.val).bijective.2 (j v)
  have e : q.indicesAt W i = j := funext hi
  subst j
  obtain ⟨x,rfl⟩ := q.pointsAt_surjective W i y
  exact ⟨⟨i,x⟩,rfl⟩

theorem isOpenMap_projectPoint : IsOpenMap (q.projectPoint (W := W)) := by
  refine isOpenMap_sigma.mpr fun j => ?_
  change IsOpenMap (Sigma.mk (q.indicesAt W j) ∘ q.pointsAt W j : H.ComponentPoints W j → G.Points W)
  apply isOpenMap_sigmaMk.comp
  apply (q.pointsAt W j).isOpenMap_of_sigmaCompact (q.pointsAt_surjective W j)
  exact continuous_pi fun v => (Component.continuous_onPoints
    ((q.localExtension v.val).map (j v))).comp (continuous_apply v)

/-- Compact sets of points in the quotient admit compact sets of lifts. -/
theorem compact_projectPoint {C : Set (G.Points W)} (hC : IsCompact C) :
    ∃ D : Set (H.Points W), IsCompact D ∧ C ⊆ q.projectPoint '' D := by
  have hn (p : H.Points W) : ∃ D : Set (H.Points W), IsCompact D ∧ D ∈ 𝓝 p := by
    rcases p with ⟨j,x⟩
    obtain ⟨B,hB,hx⟩ := exists_compact_mem_nhds x
    exact ⟨Sigma.mk j '' B,hB.image continuous_sigmaMk,isOpenMap_sigmaMk.image_mem_nhds hx⟩
  choose L hL hm using hn
  let U := fun p => q.projectPoint '' interior (L p)
  have ho : ∀ p, IsOpen (U p) := fun p => q.isOpenMap_projectPoint _ isOpen_interior
  obtain ⟨s,hs⟩ := hC.elim_finite_subcover U ho fun y _ => by
    obtain ⟨p,rfl⟩ := q.projectPoint_surjective y
    exact mem_iUnion.mpr ⟨p,p,mem_interior_iff_mem_nhds.mpr (hm p),rfl⟩
  refine ⟨⋃ p ∈ (s : Set (H.Points W)), L p,
    s.finite_toSet.isCompact_biUnion (fun p _ => hL p),fun y hy => ?_⟩
  obtain ⟨p,hp,x,hx,e⟩ := mem_iUnion₂.mp (hs hy)
  exact ⟨x,mem_iUnion₂.mpr ⟨p,hp,interior_subset hx⟩,e⟩

/-- The preimage of the central subgroup downstairs lies in the chosen
central subgroup upstairs. -/
def ReflectsTorus (Y : GlobalCentralTorus H) (Z : GlobalCentralTorus G) (W : Finset (Place F)) : Prop :=
  ∀ j x, q.pointsAt W j x ∈ (Z.embedAt W (q.indicesAt W j)).range → x ∈ (Y.embedAt W j).range

theorem reflectsTorus_of_triangle (u : GlobalCentralExtension H Q) (v : GlobalCentralExtension G Q)
    (h : ∀ p : H.Points W, u.projectPoint p = v.projectPoint (q.projectPoint p)) :
    q.ReflectsTorus u.globalKernel v.globalKernel W := by
  rintro j x ⟨z,hz⟩
  have he : u.projectPoint (W := W) ⟨j,x⟩ = u.projectPoint (W := W) ⟨j,1⟩ := by
    rw [h,h]
    exact congrArg (Sigma.mk (v.indicesAt W (q.indicesAt W j)))
      (show v.pointsAt W _ (q.pointsAt W j x) = v.pointsAt W _ (q.pointsAt W j 1) by
        rw [← hz,v.pointsAt_embedAt,map_one,map_one])
  rw [← u.pointsAt_ker,MonoidHom.mem_ker]
  exact (eq_of_heq (Sigma.mk.inj he).2).trans (map_one _)

private theorem translate_lift (h : q.ReflectsTorus Y Z W) (p t : H.Points W) (z : Z.Points W)
    (e : q.projectPoint t = ⟨(q.projectPoint p).1,
      Z.embedAt W (q.projectPoint p).1 z * (q.projectPoint p).2⟩) :
    ∃ a : Y.Points W, (⟨p.1,Y.embedAt W p.1 a * p.2⟩ : H.Points W) = t := by
  rcases p with ⟨j,x⟩
  rcases t with ⟨i,y⟩
  have hij : i = j := q.indicesAt_injective W (Sigma.mk.inj e).1
  subst i
  have he : q.pointsAt W j y = Z.embedAt W (q.indicesAt W j) z * q.pointsAt W j x :=
    eq_of_heq (Sigma.mk.inj e).2
  obtain ⟨a,ha⟩ := h j (y * x⁻¹) ⟨z,by rw [map_mul,map_inv,he,mul_inv_cancel_right]⟩
  exact ⟨a,congrArg (Sigma.mk j) (by rw [ha,inv_mul_cancel_right])⟩

/-- Equivariance of the lifted test is the only character condition needed. -/
theorem finiteHecke_pullback {ζ : Z.Character} {ξ : Y.Character} (h : q.ReflectsTorus Y Z W)
    (f : finiteHecke ζ W) (g : H.Points W → ℂ) (he : g = f.val ∘ q.projectPoint)
    (hg : ∀ j (x : H.ComponentPoints W j) z,
      g ⟨j,Y.embedAt W j z * x⟩ = ((ξ.onPlaces W z : ℂ)⁻¹) * g ⟨j,x⟩) :
    g ∈ finiteHecke ξ W := by
  subst g
  obtain ⟨_,hl,C,hC,hs⟩ := f.property
  obtain ⟨D,hD,hd⟩ := q.compact_projectPoint hC
  refine ⟨hg,hl.comp_continuous q.continuous_projectPoint,D,hD,?_⟩
  intro p hp
  have hx : q.projectPoint p ∈ closure (Function.support f.val) :=
    (closure_minimal (s := Function.support (f.val ∘ q.projectPoint))
      (t := q.projectPoint ⁻¹' closure (Function.support f.val))
      (fun _ hy => subset_closure hy) (isClosed_closure.preimage q.continuous_projectPoint)) hp
  obtain ⟨z,hz⟩ := hs _ hx
  obtain ⟨t,ht,he⟩ := hd hz
  obtain ⟨a,ha⟩ := q.translate_lift h p t z he
  exact ⟨a,ha.symm ▸ ht⟩

end GlobalCentralExtension

namespace StableLeviLabel.Presentation

variable [DecidableEq (Place F)] {a b : StableLeviLabel.Presentation V W}

theorem TensorChange.preservesFinite_of_pull (D : a.TensorChange b)
    (q : GlobalCentralExtension b.G a.G) (h : q.ReflectsTorus b.Z a.Z (W \ V))
    (he : ∀ f, (D.extra f).val = pullExtra a b q f) : D.PreservesFinite := by
  intro f hf
  exact q.finiteHecke_pullback h (ζ := a.ζ) ⟨_,hf⟩ _ (he f) (b.Y.P.equivariant (D.extra f))

theorem preservesFinite_tensorChangeOfPullback
    (q : GlobalCentralExtension b.G a.G) (h : q.ReflectsTorus b.Z a.Z (W \ V))
    (P : Descent.BasisTransport a.D b.D) (R : Descent.BasisTransport a.Y.D b.Y.D)
    (hp : P.PullsTests q) (hr : R.PullsTests q)
    (hi : ∀ p, a.ζ.IsUnipotentPart V p → b.ζ.IsUnipotentPart V (P.part p))
    (hc : ∀ t, Compatible (a := a.label) (b := b.label) t (R.test t))
    (hm : ∀ g, pullExtra a b q g ∈ b.Y.P.tests) :
    (tensorChangeOfPullback a b q P R hp hr hi hc hm).PreservesFinite :=
  TensorChange.preservesFinite_of_pull _ q h (fun _ => rfl)

end StableLeviLabel.Presentation
end Langlands.Stabilization.Geometric
