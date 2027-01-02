import Langlands.Stabilization.Geometric.MeasuredInnerTransport
import Langlands.Stabilization.Geometric.Descent.UnipotentOrbit

/-! # Descent of tests at the added places along central projections -/

noncomputable section
open Langlands.Global Langlands.TraceFormula.Ordinary.RationalTest Set Topology
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace Langlands.Stabilization.Geometric
open OrbitalLift PlaceProjection
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact place_locallyCompact component_secondCountable place_secondCountable

variable {F : Type} [Field F] [NumberField F] {H G Q : GlobalKGroup F}
    {V W : Finset (Place F)} {Y : GlobalCentralTorus H} {Z : GlobalCentralTorus G}
    {ξ : Y.Character} {ζ : Z.Character}

namespace GlobalCentralExtension

variable (q : GlobalCentralExtension H G)

/-- The chosen upstairs torus projects into the downstairs torus and
the characters agree on each projected element. -/
def ProjectsCharacter (ξ : Y.Character) (ζ : Z.Character) (W : Finset (Place F)) : Prop :=
  ∀ j (a : Y.Points W), ∃ z : Z.Points W,
    q.pointsAt W j (Y.embedAt W j a) = Z.embedAt W (q.indicesAt W j) z ∧
    ξ.onPlaces W a = ζ.onPlaces W z

variable {q}

theorem ProjectsCharacter.eq (h : q.ProjectsCharacter ξ ζ W)
    {j : H.Indices W} {a : Y.Points W} {z : Z.Points W}
    (he : q.pointsAt W j (Y.embedAt W j a) = Z.embedAt W (q.indicesAt W j) z) :
    ξ.onPlaces W a = ζ.onPlaces W z := by
  obtain ⟨t,ht,hc⟩ := h j a
  exact hc.trans (congrArg _ (Z.embedAt_injective W _ (ht.symm.trans he)))

private theorem constant_on_fibre (hr : q.ReflectsTorus Y Z W) (hc : q.ProjectsCharacter ξ ζ W)
    (f : finiteHecke ξ W) {p t : H.Points W} (he : q.projectPoint p = q.projectPoint t) :
    f.val p = f.val t := by
  rcases p with ⟨j,x⟩
  rcases t with ⟨i,y⟩
  have hij : j = i := q.indicesAt_injective W (Sigma.mk.inj he).1
  subst i
  have hx : q.pointsAt W j x = q.pointsAt W j y := eq_of_heq (Sigma.mk.inj he).2
  have hz : q.pointsAt W j (x * y⁻¹) = Z.embedAt W (q.indicesAt W j) 1 := by
    rw [map_mul,map_inv,hx,mul_inv_cancel,map_one]
  obtain ⟨a,ha⟩ := hr j _ ⟨1,hz.symm⟩
  have hξ := hc.eq (j := j) (a := a) (z := 1) (by rw [ha,hz])
  have h := f.property.1 j y a
  rwa [ha,inv_mul_cancel_right,hξ,map_one,Units.val_one,inv_one,one_mul] at h

/-- Descent is unique even before imposing support and character conditions,
since the projection on points is surjective. -/
theorem finiteHecke_descent (hr : q.ReflectsTorus Y Z W) (hc : q.ProjectsCharacter ξ ζ W)
    (f : finiteHecke ξ W) : ∃! g : finiteHecke ζ W, g.val ∘ q.projectPoint = f.val := by
  choose lift hl using (q.projectPoint_surjective (W := W))
  let g := f.val ∘ lift
  have he : g ∘ q.projectPoint = f.val := by
    funext p
    exact constant_on_fibre hr hc f (hl _)
  have he' (p : H.Points W) : g (q.projectPoint p) = f.val p := congrFun he p
  have hm : g ∈ finiteHecke ζ W := by
    obtain ⟨_,hf,C,hC,hs⟩ := f.property
    refine ⟨?_,?_,q.projectPoint '' C,hC.image q.continuous_projectPoint,?_⟩
    · intro k y z
      obtain ⟨⟨j,x⟩,hx⟩ := q.projectPoint_surjective (W := W) ⟨k,y⟩
      change (⟨q.indicesAt W j,q.pointsAt W j x⟩ : G.Points W) = ⟨k,y⟩ at hx
      cases hx
      obtain ⟨t,ht⟩ := q.pointsAt_surjective W j (Z.embedAt W (q.indicesAt W j) z)
      obtain ⟨a,ha⟩ := hr j t ⟨z,ht.symm⟩
      have hz := hc.eq (j := j) (a := a) (z := z) (by rw [ha,ht])
      have hx := he' ⟨j,Y.embedAt W j a * x⟩
      rw [GlobalCentralExtension.projectPoint] at hx
      simp only [map_mul,ha,ht] at hx
      rw [hx]
      have h := f.property.1 j x a
      rw [ha,hz] at h
      exact h.trans (congrArg _ (he' ⟨j,x⟩).symm)
    · intro s
      rw [← Set.image_preimage_eq (g ⁻¹' s) q.projectPoint_surjective]
      apply q.isOpenMap_projectPoint
      rw [← Set.preimage_comp,he]
      exact hf _
    · intro p hp
      obtain ⟨⟨j,x⟩,rfl⟩ := q.projectPoint_surjective p
      have hx : (⟨j,x⟩ : H.Points W) ∈ closure (Function.support f.val) := by
        rw [← he]
        exact q.isOpenMap_projectPoint.preimage_closure_subset_closure_preimage
          (s := Function.support g) hp
      obtain ⟨a,ha⟩ := hs _ hx
      obtain ⟨z,hz,_⟩ := hc j a
      exact ⟨z,_,ha,congrArg (Sigma.mk (q.indicesAt W j))
        (show q.pointsAt W j (Y.embedAt W j a * x) = Z.embedAt W (q.indicesAt W j) z * q.pointsAt W j x by rw [map_mul,hz])⟩
  refine ⟨⟨g,hm⟩,he,?_⟩
  intro t ht
  apply Subtype.ext
  funext p
  obtain ⟨x,rfl⟩ := q.projectPoint_surjective p
  exact congrFun (ht.trans he.symm) x

end GlobalCentralExtension

namespace StableLeviLabel.Presentation.TensorChange.Projection

variable [DecidableEq (Place F)] {a b : StableLeviLabel.Presentation V W}
    {P : a.TensorChange b} (p : P.Projection)

theorem lift (hc : p.q.ProjectsCharacter b.ζ a.ζ (W \ V))
    (ha : finiteHecke a.ζ (W \ V) ≤ a.Y.P.tests) (g : b.Y.P.tests)
    (hg : g.val ∈ finiteHecke b.ζ (W \ V)) :
    ∃ f : a.Y.P.tests, f.val ∈ finiteHecke a.ζ (W \ V) ∧ P.extra f = g := by
  obtain ⟨f,hf,_⟩ := GlobalCentralExtension.finiteHecke_descent p.reflects hc ⟨_,hg⟩
  exact ⟨⟨_,ha f.property⟩,f.property,Subtype.ext ((p.pull _).trans hf)⟩

end StableLeviLabel.Presentation.TensorChange.Projection
end Langlands.Stabilization.Geometric
