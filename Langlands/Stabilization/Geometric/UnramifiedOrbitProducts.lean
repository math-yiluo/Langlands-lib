import Langlands.Stabilization.Geometric.UnipotentStableTensors
import Langlands.Stabilization.Geometric.UnipotentHeightCorrection

/-! # Products of ordinary orbits with an unrestricted finite factor -/

noncomputable section
open Langlands.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {V S : Finset (Place F)}

namespace GlobalCentralTorus

/-- Orbit with arbitrary conjugators. No height restriction is imposed
on its representative. -/
def fullOrbit (Z : GlobalCentralTorus G) (x : G.Points S) :=
  Z.orbit (fun _ => ⊤) x.1 x.2

theorem fullOrbit_eq (Z : GlobalCentralTorus G)
    (hs : ∀ w : InfinitePlace F, Sum.inl w ∈ S) (x : G.Points S) :
    Z.fullOrbit x = Z.orbit (Z.domain S) x.1 x.2 := by
  ext y
  constructor
  · rintro ⟨z,g,rfl⟩
    obtain ⟨a,ha⟩ := (Z.heightCorrection hs).conjugator x.1 x.2 (MulAut.conj g.val x.2)
      (fun v => isConj_iff.mpr ⟨g.val v,rfl⟩)
    exact ⟨z,a,by rw [ha]⟩
  · rintro ⟨z,g,rfl⟩
    exact ⟨z,⟨g.val,trivial⟩,rfl⟩

theorem restrict_fullOrbit (Z : GlobalCentralTorus G) (h : V ⊆ S) {x y : G.Points S}
    (hy : y ∈ Z.fullOrbit x) : G.restrictPoints h y ∈ Z.fullOrbit (G.restrictPoints h x) := by
  obtain ⟨z,g,rfl⟩ := hy
  exact ⟨(fun v => z ⟨v.val,h v.property⟩), ⟨fun v => g.val ⟨v.val,h v.property⟩,trivial⟩,rfl⟩

private theorem coordinate {j : G.Indices S} {x y : G.ComponentPoints S j}
    (hy : (⟨j,y⟩ : G.Points S) ∈ Z.fullOrbit ⟨j,x⟩) (v : S) :
    ∃ (z : Z.LocalPoints v.val) (g : ((G.localGroup v.val).component (j v)).points),
      y v = Langlands.GroupScheme.rationalPoints.map ((Z.localTorus v.val).embed (j v)) z *
        MulAut.conj g (x v) := by
  obtain ⟨z,g,e⟩ := hy
  exact ⟨z v,g.val v,congrFun (eq_of_heq (Sigma.mk.inj e).2) v⟩

variable [DecidableEq (Place F)]

theorem indices_eq_of_restrict (h : V ⊆ S) {x y : G.Points S}
    (hv : (G.restrictPoints h y).1 = (G.restrictPoints h x).1)
    (hw : (G.restrictPoints (V := S \ V) Finset.sdiff_subset y).1 =
      (G.restrictPoints Finset.sdiff_subset x).1) : y.1 = x.1 := by
  funext v
  by_cases ha : v.val ∈ V
  · exact congrFun hv ⟨v.val,ha⟩
  · exact congrFun hw ⟨v.val,Finset.mem_sdiff.mpr ⟨v.property,ha⟩⟩

/-- The inverse image of a rectangle under the two restrictions. -/
def classProduct (h : V ⊆ S) (c : Set (G.Points V)) (k : Set (G.Points (S \ V))) :
    Set (G.Points S) :=
  {x | G.restrictPoints h x ∈ c ∧ G.restrictPoints Finset.sdiff_subset x ∈ k}

theorem fullOrbit_product (Z : GlobalCentralTorus G) (h : V ⊆ S) (x : G.Points S) :
    Z.fullOrbit x = classProduct h (Z.fullOrbit (G.restrictPoints h x))
      (Z.fullOrbit (G.restrictPoints Finset.sdiff_subset x)) := by
  ext y
  refine ⟨fun hy => ⟨Z.restrict_fullOrbit h hy,Z.restrict_fullOrbit _ hy⟩, ?_⟩
  rintro ⟨hv,hw⟩
  have he : y.1 = x.1 := by
    apply indices_eq_of_restrict h
    · obtain ⟨_,_,e⟩ := hv
      have hi := congrArg Sigma.fst e
      exact hi
    · obtain ⟨_,_,e⟩ := hw
      have hi := congrArg Sigma.fst e
      exact hi
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  change j = i at he
  subst j
  have hp (v : S) :
      ∃ (z : Z.LocalPoints v.val) (g : ((G.localGroup v.val).component (i v)).points),
        y v = Langlands.GroupScheme.rationalPoints.map ((Z.localTorus v.val).embed (i v)) z *
          MulAut.conj g (x v) := by
    by_cases ha : v.val ∈ V
    · exact coordinate hv ⟨v.val,ha⟩
    · exact coordinate hw ⟨v.val,Finset.mem_sdiff.mpr ⟨v.property,ha⟩⟩
  choose z g heq using hp
  exact ⟨z,⟨g,trivial⟩,congrArg (Sigma.mk i) (funext heq)⟩

theorem orbit_product (Z : GlobalCentralTorus G) (h : V ⊆ S)
    (hv : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (x : G.Points S) :
    Z.orbit (Z.domain S) x.1 x.2 = classProduct h
      (Z.orbit (Z.domain V) (G.restrictPoints h x).1 (G.restrictPoints h x).2)
      (Z.fullOrbit (G.restrictPoints Finset.sdiff_subset x)) := by
  rw [← Z.fullOrbit_eq (fun w => h (hv w)) x, Z.fullOrbit_product h x, Z.fullOrbit_eq hv]

theorem classProduct_inj (h : V ⊆ S) {c d : Set (G.Points V)}
    {k l : Set (G.Points (S \ V))} (hc : c.Nonempty) (hk : k.Nonempty)
    (he : classProduct h c k = classProduct h d l) : c = d ∧ k = l := by
  have hi (x : G.Points V) (y : G.Points (S \ V)) : x ∈ c ∧ y ∈ k ↔ x ∈ d ∧ y ∈ l := by
    obtain ⟨z,hz,hw⟩ := GlobalKGroup.exists_restrictPoints h x y
    have e : z ∈ classProduct h c k ↔ z ∈ classProduct h d l := by rw [he]
    simpa only [classProduct, Set.mem_ofPred_eq, hz, hw] using e
  obtain ⟨x,hx⟩ := hc
  obtain ⟨y,hy⟩ := hk
  obtain ⟨hd,hl⟩ := (hi x y).mp ⟨hx,hy⟩
  exact ⟨Set.ext fun a => by simpa only [hy,hl,and_true] using hi a y,
    Set.ext fun b => by simpa only [hx,hd,true_and] using hi x b⟩

omit [NumberField F] in
theorem prod_restrict {B : Type*} [CommMonoid B] (h : V ⊆ S) (f : S → B) :
    (∏ v, f v) = (∏ v : ↥(S \ V), f ⟨v.val,Finset.sdiff_subset v.property⟩) *
      ∏ v : V, f ⟨v.val,h v.property⟩ := by
  let a := fun v : Place F => if hv : v ∈ S then f ⟨v,hv⟩ else 1
  have eh (T : Finset (Place F)) (ht : T ⊆ S) :
      (∏ v : T, f ⟨v.val,ht v.property⟩) = ∏ v ∈ T, a v := by
    rw [← Finset.prod_coe_sort (f := a) (s := T)]
    refine Finset.prod_congr rfl ?_
    intro v _
    symm
    exact dite_eq_left (ht v.property)
  rw [eh _ Finset.sdiff_subset, eh _ h, Finset.prod_sdiff h]
  exact eh S (Finset.Subset.refl S)

theorem Character.onPlaces_restrict {ζ : Z.Character} (h : V ⊆ S) (z : Z.Points S) :
    ζ.onPlaces S z =
      ζ.onPlaces (S \ V) (fun v => z ⟨v.val,Finset.sdiff_subset v.property⟩) *
      ζ.onPlaces V (fun v => z ⟨v.val,h v.property⟩) :=
  prod_restrict h fun v => ζ.localCharacter v.val (z v)

theorem height_restrict (h : V ⊆ S) (i : G.Index) (x : G.ComponentPoints S (G.indices S i)) :
    G.height S i x =
      G.height (S \ V) i (fun v => x ⟨v.val,Finset.sdiff_subset v.property⟩) *
      G.height V i (fun v => x ⟨v.val,h v.property⟩) :=
  prod_restrict h fun v => G.localHeight i v.val (x v)

end GlobalCentralTorus

end Langlands.Stabilization.Geometric
