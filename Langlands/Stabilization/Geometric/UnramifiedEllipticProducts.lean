import Langlands.Stabilization.Geometric.UnramifiedPowerBounds
import Langlands.Stabilization.Geometric.UnramifiedEllipticProjection

/-! Rational witnesses in products of orbital classes. -/

noncomputable section
open Langlands.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {V S : Finset (Place F)}

namespace GlobalCentralTorus

attribute [local instance] Component.pointTopology

/-- A rational elliptic element bounded outside the larger set and
bounded modulo the torus at the added places can be adjusted within
its original local class to be bounded outside the original set. -/
def RationalAdjustment (Z : GlobalCentralTorus G) (V S : Finset (Place F)) : Prop :=
  ∀ (i : G.Index) (x s : (G.component i).points),
    (G.component i).HasSemisimplePart x s → (G.component i).Elliptic s →
    G.BoundedOutside S i x → Z.IsBoundedModulo (S \ V) (G.rationalAt (S \ V) i x) →
    ∃ y t : (G.component i).points, (G.component i).HasSemisimplePart y t ∧
      (G.component i).Elliptic t ∧ G.BoundedOutside V i y ∧
      (⟨G.indices V i,G.rationalAt V i y⟩ : G.Points V) ∈
        Z.fullOrbit ⟨G.indices V i,G.rationalAt V i x⟩

theorem CompactImages.adjustment (h : Z.CompactImages (S \ V)) :
    Z.RationalAdjustment V S :=
  fun _ x s hs he hb hm =>
    ⟨x,s,hs,he,h.boundedOutside hb hm,Z.mem_orbit (fun _ => ⊤) _ _⟩

theorem bounded_rational_factor (Z : GlobalCentralTorus G) {i : G.Index}
    {x : (G.component i).points} (hb : G.BoundedOutside V i x) :
    ∃ k : Z.unramifiedClasses V S,
      (⟨G.indices (S \ V) i,G.rationalAt (S \ V) i x⟩ : G.Points (S \ V)) ∈ k.val := by
  let W := S \ V
  let j := G.indices W i
  let y : G.Points W := ⟨j,G.rationalAt W i x⟩
  have hm := Z.mem_orbit (fun _ => ⊤) y.1 y.2
  refine ⟨⟨Z.fullOrbit y,⟨j,⟨y.2,trivial⟩,rfl⟩,y,hm,?_⟩,hm⟩
  have h (v : W) : ∃ K : Subgroup ((G.localGroup v.val).component (j v)).points,
      IsCompact (K : Set ((G.localGroup v.val).component (j v)).points) ∧ y.2 v ∈ K :=
    hb v.val (Finset.mem_sdiff.mp v.property).2
  choose K hK hy using h
  refine ⟨_,isCompact_univ_pi hK,fun n => ⟨1,?_⟩⟩
  rw [map_one,mul_one]
  exact fun v _ => (K v).zpow_mem (hy v) n

end GlobalCentralTorus

namespace CoefficientCase.Enlargement

open GlobalCentralTorus

variable {A : CoefficientCase.{u,v,w,r} F} (Y : A.Enlargement S)

theorem productClass_eq (c : A.ζ.OrbitalClass A.V) (k : A.Z.unramifiedClasses A.V S) :
    (Y.P.productClass c k).val = classProduct Y.P.subset c.val k.val := by
  obtain ⟨_,j,a,_,hc,_⟩ := c.property
  obtain ⟨b,hb,_⟩ := k.property.2
  obtain ⟨z,hv,hw⟩ := GlobalKGroup.exists_restrictPoints Y.P.subset
    (⟨j,a.val⟩ : A.G.Points A.V) b
  have h := Y.P.productClass_mem c k z (by rw [hv,hc]; exact A.Z.mem_orbit _ _ _)
    (by rwa [hw])
  rw [← A.Z.orbit_eq_of_point h, A.Z.orbit_product Y.P.subset A.T.arch z,
    hv,hw,fullOrbit_eq_of_mem k.property.1 hb,hc]

theorem elliptic_factor (c : A.ζ.OrbitalClass A.V) (h : IsGlobalElliptic A.G A.V c.val) :
    ∃ k : A.Z.unramifiedClasses A.V S, IsGlobalElliptic A.G S (Y.P.productClass c k).val := by
  obtain ⟨i,x,s,hs,he,hc,hb⟩ := h
  obtain ⟨k,hk⟩ := A.Z.bounded_rational_factor (S := S) hb
  exact ⟨k,i,x,s,hs,he,Y.P.productClass_mem c k _ hc hk,
    fun v hv => hb v fun h => hv (Y.P.subset h)⟩

theorem elliptic_projection (h : A.Z.RationalAdjustment A.V S)
    (c : A.ζ.OrbitalClass A.V) (k : A.Z.unramifiedClasses A.V S)
    (hd : IsGlobalElliptic A.G S (Y.P.productClass c k).val) :
    IsGlobalElliptic A.G A.V c.val := by
  obtain ⟨i,x,s,hs,he,hx,hb⟩ := hd
  rw [Y.productClass_eq] at hx
  have hc : (⟨A.G.indices A.V i,A.G.rationalAt A.V i x⟩ : A.G.Points A.V) ∈ c.val := hx.1
  obtain ⟨y,t,ht,hy,ho,hm⟩ := h i x s hs he hb
    (isBoundedModulo_of_mem (k := k) hx.2)
  rw [A.Z.fullOrbit_eq A.T.arch,A.Z.orbit_eq_of_point hc] at hm
  exact ⟨i,y,t,ht,hy,hm,ho⟩

theorem elliptic_iff_product (h : A.Z.RationalAdjustment A.V S)
    (c : A.ζ.OrbitalClass A.V) : IsGlobalElliptic A.G A.V c.val ↔
      ∃ k : A.Z.unramifiedClasses A.V S, IsGlobalElliptic A.G S (Y.P.productClass c k).val :=
  ⟨Y.elliptic_factor c,fun ⟨k,hk⟩ => Y.elliptic_projection h c k hk⟩

/-- Reflection of orbital basis membership outside the unipotent part. -/
def ReflectsOrbital : Prop :=
  ∀ a k, Y.I.product a k ∈ Y.D.Γorb → Y.I.product a k ∉ Y.D.Γunip → a ∈ A.D.Γorb

theorem remaining_of_reflection (h : A.Z.RationalAdjustment A.V S)
    (hr : Y.ReflectsOrbital) : Y.RemainingElliptic := by
  intro a k d eq hd hu
  obtain ⟨c,rfl⟩ := hr a k ⟨d,eq.symm⟩ (by rwa [eq])
  have hp : Y.I.product (A.D.orbital c) k = Y.D.orbital (Y.P.productClass c k) :=
    Finsupp.single_left_injective (one_ne_zero : (1 : ℂ) ≠ 0)
      ((Y.I.pair_eq _ _).symm.trans (Y.P.pair_orbital c k))
  obtain rfl := Y.D.orbital.injective (eq.symm.trans hp)
  have he := Y.elliptic_projection h c k hd
  obtain ⟨i,x,_,_,_,hx,_⟩ := hd
  refine ⟨⟨_,A.G.rationalAt S i x⟩,c,k,hx,?_⟩
  rw [Y.productClass_eq] at hx
  exact ⟨hx.1,hx.2,he⟩

end CoefficientCase.Enlargement
end Langlands.Stabilization.Geometric
