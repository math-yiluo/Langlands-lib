import Langlands.Stabilization.Geometric.UnramifiedOrbitProducts
import Langlands.Stabilization.Geometric.KGroupCentreHeight
import Langlands.Stabilization.Geometric.Descent.UnipotentBlocks

/-! Power bounds for the restrictions of rational elliptic representatives. -/

noncomputable section
open Langlands.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
universe u

namespace Langlands.Stabilization.Geometric.GlobalCentralTorus

open Descent
attribute [local instance] Component.pointTopology Component.isTopologicalGroup_points

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {V W S : Finset (Place F)}

private theorem orbit_mul {j : G.Indices W} (z t : Z.Points W)
    (g h x : G.ComponentPoints W j) :
    Z.embedAt W j t * MulAut.conj g (Z.embedAt W j z * MulAut.conj h x) =
    Z.embedAt W j (t*z) * MulAut.conj (g*h) x := by
  rw [map_mul (MulAut.conj g), Z.conj_embedAt, map_mul (Z.embedAt W j), mul_assoc,
    map_mul (MulAut.conj : G.ComponentPoints W j →* _), MulAut.mul_apply]

theorem fullOrbit_eq_of_mem {c : Set (G.Points W)}
    (hc : c ∈ Z.Classes (fun _ => ⊤)) {x : G.Points W} (hx : x ∈ c) :
    Z.fullOrbit x = c := by
  obtain ⟨j,a,rfl⟩ := hc
  obtain ⟨z,h,rfl⟩ := hx
  apply Set.Subset.antisymm
  · rintro _ ⟨t,g,rfl⟩
    refine ⟨t * z,g * h,?_⟩
    exact congrArg (Sigma.mk j) (orbit_mul z t g.val h.val a.val)
  · rintro _ ⟨t,g,rfl⟩
    refine ⟨t * z⁻¹,g * h⁻¹,?_⟩
    exact congrArg (Sigma.mk j) (by
      simpa only [inv_mul_cancel_right, Subgroup.coe_mul, Subgroup.coe_inv] using
        (orbit_mul z (t * z⁻¹) (g.val * h.val⁻¹) h.val a.val).symm)

private theorem centralFactor (j : G.Indices W) (a : G.ComponentPoints W j) (z : Z.Points W) :
    Commute (Z.embedAt W j z) a := by
  have h := Z.conj_embedAt j a z
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at h
  exact h.symm

theorem IsBoundedModulo.of_orbit {x y : G.Points W}
    (hx : Z.IsBoundedModulo W x.2) (hy : y ∈ Z.fullOrbit x) :
    Z.IsBoundedModulo W y.2 := by
  obtain ⟨z,h,rfl⟩ := hy
  obtain ⟨C,hC,hx⟩ := hx
  have hg : Continuous (MulAut.conj h.val) :=
    (continuous_const (y := h.val) |>.mul continuous_id |>.mul
      (continuous_const (y := h.val⁻¹)))
  refine ⟨_,hC.image hg,fun n => ?_⟩
  obtain ⟨t,ht⟩ := hx n
  refine ⟨(z ^ n)⁻¹ * t,_,ht,?_⟩
  change MulAut.conj h.val _ =
    (Z.embedAt W x.1 z * MulAut.conj h.val x.2) ^ n * Z.embedAt W x.1 _
  rw [map_mul, Z.conj_embedAt, map_zpow, (centralFactor _ _ z).eq,
    (centralFactor _ _ z).symm.mul_zpow,
    map_mul, map_inv, map_zpow, mul_assoc, ← mul_assoc (Z.embedAt W x.1 z ^ n),
    mul_inv_cancel, one_mul]

theorem isBoundedModulo_of_mem {k : ↥(Z.BoundedClasses W)} {x : G.Points W}
    (hx : x ∈ k.val) : Z.IsBoundedModulo W x.2 := by
  obtain ⟨y,hy,hm⟩ := k.property.2
  exact hm.of_orbit (by rwa [fullOrbit_eq_of_mem k.property.1 hy])

/-- Each local tuple of central elements has image in a common compact
set for the given tuple of components. -/
def CompactImages (Z : GlobalCentralTorus G) (W : Finset (Place F)) : Prop :=
  ∀ j : G.Indices W, IsCompact (Set.range (Z.embedAt W j))

theorem CompactImages.of_finite (Z : GlobalCentralTorus G) (W : Finset (Place F))
    [Finite (Z.Points W)] : Z.CompactImages W :=
  fun j => (Set.finite_range (Z.embedAt W j)).isCompact

theorem CompactImages.of_local
    (h : ∀ (v : W) (i : (G.localGroup v.val).Index),
      IsCompact (Set.range (Langlands.GroupScheme.rationalPoints.map
        ((Z.localTorus v.val).embed i)))) : Z.CompactImages W := by
  intro j
  let b (v : W) := Langlands.GroupScheme.rationalPoints.map ((Z.localTorus v.val).embed (j v))
  have he : Set.range (Z.embedAt W j) = Set.univ.pi (fun v => Set.range (b v)) := by
    ext a
    constructor
    · rintro ⟨z,rfl⟩ v _
      exact ⟨z v,rfl⟩
    · intro ha
      choose z hz using fun v => ha v (Set.mem_univ v)
      exact ⟨z,funext hz⟩
  rw [he]
  exact isCompact_univ_pi fun v => h v (j v)

theorem CompactImages.powers (h : Z.CompactImages W) {j : G.Indices W}
    {x : G.ComponentPoints W j} (hx : Z.IsBoundedModulo W x) :
    ∃ C : Set (G.ComponentPoints W j), IsCompact C ∧ ∀ n : ℤ, x ^ n ∈ C := by
  obtain ⟨C,hC,hm⟩ := hx
  refine ⟨_,(hC.prod (h j)).image (continuous_fst.mul continuous_snd.inv),fun n => ?_⟩
  obtain ⟨z,hz⟩ := hm n
  exact ⟨(_,Z.embedAt W j z),⟨hz,z,rfl⟩,mul_inv_cancel_right _ _⟩

theorem CompactImages.boundedOutside [DecidableEq (Place F)]
    (h : Z.CompactImages (S \ V)) {i : G.Index} {x : (G.component i).points}
    (hx : G.BoundedOutside S i x)
    (hw : Z.IsBoundedModulo (S \ V) (G.rationalAt (S \ V) i x)) :
    G.BoundedOutside V i x := by
  obtain ⟨C,hC,hn⟩ := h.powers hw
  intro v hv
  by_cases hs : v ∈ S
  · let w : ↥(S \ V) := ⟨v,Finset.mem_sdiff.mpr ⟨hs,hv⟩⟩
    apply (Component.isBoundedPoint_iff _ _).mp
    exact ⟨_,hC.image (continuous_apply w),fun n => ⟨_,hn n,rfl⟩⟩
  · exact hx v hs

end Langlands.Stabilization.Geometric.GlobalCentralTorus
