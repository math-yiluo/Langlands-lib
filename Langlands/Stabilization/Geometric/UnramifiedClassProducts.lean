import Langlands.Stabilization.Geometric.UnramifiedOrbitProducts
import Langlands.Stabilization.Geometric.Descent.DescendantHeight

/-! # Ordinary orbital classes with an added semisimple factor -/

noncomputable section
open Langlands.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V S : Finset (Place F)}

namespace GlobalCentralTorus

/-- An added point whose height is central for every global component
lifting the local tuple of indices. -/
def CentralAtAllLifts (Z : GlobalCentralTorus G) (y : G.Points V) : Prop :=
  ∀ (i : G.Index) (x : G.ComponentPoints V (G.indices V i)),
    (⟨G.indices V i,x⟩ : G.Points V) = y → x ∈ Z.componentDomain V i

/-- Semisimple factors of central height, without a boundedness condition. -/
def semisimpleFactors (Z : GlobalCentralTorus G) (V : Finset (Place F)) :
    Set (Set (G.Points V)) :=
  {k | ∃ y : G.Points V, k = Z.fullOrbit y ∧ Z.CentralAtAllLifts y ∧
    ∀ v : V, ((G.localGroup v.val).component (y.1 v)).Semisimple (y.2 v)}

theorem semisimpleFactors_classes (Z : GlobalCentralTorus G) (V : Finset (Place F)) :
    Z.semisimpleFactors V ⊆ Z.Classes (V := V) (fun _ => ⊤) := by
  rintro _ ⟨y,rfl,_⟩
  exact ⟨y.1,⟨y.2,trivial⟩,rfl⟩

private def trivialOnStabilizer (ζ : Z.Character) (x : G.Points V) : Prop :=
  ∀ (z : Z.Points V) (g : G.ComponentPoints V x.1),
    Z.embedAt V x.1 z * x.2 = MulAut.conj g x.2 → ζ.onPlaces V z = 1

private theorem compatible_of_domain (hv : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {j : G.Indices V} {x : Z.domain V j}
    (hx : ∀ z : Z.Points V, (∃ g : Z.domain V j,
      Z.embedAt V j z * x.val = MulAut.conj g.val x.val) → ζ.onPlaces V z = 1) :
    trivialOnStabilizer ζ ⟨j,x.val⟩ := by
  intro z g e
  obtain ⟨a,ha⟩ := (Z.heightCorrection hv).conjugator j x.val (MulAut.conj g x.val)
    (fun v => isConj_iff.mpr ⟨g v,rfl⟩)
  exact hx z ⟨a,e.trans ha.symm⟩

private def jordan (x s : G.Points V) : Prop :=
  ∃ (i : G.Indices V) (a b : G.ComponentPoints V i),
    x = ⟨i,a⟩ ∧ s = ⟨i,b⟩ ∧
      ∀ v : V, ((G.localGroup v.val).component (i v)).HasSemisimplePart (a v) (b v)

private theorem jordan_at {i : G.Indices V} {a b : G.ComponentPoints V i}
    (h : jordan (G := G) ⟨i,a⟩ ⟨i,b⟩) (v : V) :
    ((G.localGroup v.val).component (i v)).HasSemisimplePart (a v) (b v) := by
  obtain ⟨j,x,y,e,d,hj⟩ := h
  have hi : i = j := (Sigma.mk.inj e).1
  subst j
  rw [eq_of_heq (Sigma.mk.inj e).2,eq_of_heq (Sigma.mk.inj d).2]
  exact hj v

variable [DecidableEq (Place F)]

theorem CentralAtAllLifts.join (h : V ⊆ S) (hv : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {x : G.Points S} (hw : Z.CentralAtAllLifts
      (G.restrictPoints (V := S \ V) Finset.sdiff_subset x))
    (hx : (G.restrictPoints h x).2 ∈ Z.domain V (G.restrictPoints h x).1) :
    x.2 ∈ Z.domain S x.1 := by
  obtain ⟨j,x⟩ := x
  obtain ⟨i,hi⟩ := G.onto S j
  change G.indices S i = j at hi
  subst j
  let a : G.ComponentPoints V (G.indices V i) := fun v => x ⟨v.val,h v.property⟩
  let b : G.ComponentPoints (S \ V) (G.indices (S \ V) i) :=
    fun v => x ⟨v.val,Finset.sdiff_subset v.property⟩
  change a ∈ Z.domain V (G.indices V i) at hx
  rw [Z.domain_indices hv] at hx
  change x ∈ Z.domain S (G.indices S i)
  rw [Z.domain_indices (fun w => h (hv w))]
  change G.height S i x ∈ Z.heightImage i
  rw [height_restrict h]
  exact (Z.heightImage i).mul_mem (hw i b rfl) hx

private theorem compatible_join (h : V ⊆ S) (x : G.Points S)
    (hv : trivialOnStabilizer ζ (G.restrictPoints h x))
    (hw : trivialOnStabilizer ζ (G.restrictPoints (V := S \ V) Finset.sdiff_subset x)) :
    trivialOnStabilizer ζ x := by
  intro z g e
  rw [Character.onPlaces_restrict h, hw _ (fun v => g ⟨v.val,Finset.sdiff_subset v.property⟩)
    (funext fun v => congrFun e ⟨v.val,Finset.sdiff_subset v.property⟩),
    hv _ (fun v => g ⟨v.val,h v.property⟩) (funext fun v => congrFun e ⟨v.val,h v.property⟩),
    one_mul]

private theorem jordan_join (h : V ⊆ S) {x s : G.Points S}
    (hv : jordan (G.restrictPoints h x) (G.restrictPoints h s))
    (hw : jordan (G.restrictPoints (V := S \ V) Finset.sdiff_subset x)
      (G.restrictPoints Finset.sdiff_subset s)) : jordan x s := by
  have hi : x.1 = s.1 := by
    apply indices_eq_of_restrict h
    · obtain ⟨_,_,_,e,d,_⟩ := hv
      rw [e,d]
    · obtain ⟨_,_,_,e,d,_⟩ := hw
      rw [e,d]
  obtain ⟨i,x⟩ := x
  obtain ⟨j,s⟩ := s
  change i = j at hi
  subst j
  refine ⟨i,x,s,rfl,rfl,fun v => ?_⟩
  by_cases ha : v.val ∈ V
  · exact jordan_at hv ⟨v.val,ha⟩
  · exact jordan_at hw ⟨v.val,Finset.mem_sdiff.mpr ⟨v.property,ha⟩⟩

variable (h : V ⊆ S) (hv : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    (hw : ∀ j, ∀ y g : G.ComponentPoints (S \ V) j, ∀ z : Z.Points (S \ V),
      Z.embedAt (S \ V) j z * y = g * y * g⁻¹ → ζ.onPlaces (S \ V) z = 1)

include hv hw in
private theorem semisimple_product (c : ζ.SS V) (k : ↥(Z.semisimpleFactors (S \ V))) :
    classProduct h c.val k.val ∈ ζ.semisimpleClasses (Z.domain S) := by
  obtain ⟨i,s,ec,hs,hc⟩ := c.property
  obtain ⟨y,ek,hy,ht⟩ := k.property
  obtain ⟨x,ex,ey⟩ := GlobalKGroup.exists_restrictPoints h (⟨i,s.val⟩ : G.Points V) y
  have hd : x.2 ∈ Z.domain S x.1 := by
    apply CentralAtAllLifts.join h hv
    · rw [ey]
      exact hy
    · rw [ex]
      exact s.property
  refine ⟨x.1,⟨x.2,hd⟩,?_,?_,?_⟩
  · rw [Z.orbit_product h hv x,ex,ey,ec,ek]
  · intro v
    by_cases ha : v.val ∈ V
    · have hv' : ∀ w : V, ((G.localGroup w.val).component
          ((G.restrictPoints h x).1 w)).Semisimple ((G.restrictPoints h x).2 w) := by
        rw [ex]
        exact hs
      exact hv' ⟨v.val,ha⟩
    · rw [← ey] at ht
      exact ht ⟨v.val,Finset.mem_sdiff.mpr ⟨v.property,ha⟩⟩
  · have hp : trivialOnStabilizer ζ (G.restrictPoints h x) := by
      rw [ex]
      exact compatible_of_domain hv hc
    intro z hz
    obtain ⟨g,e⟩ := hz
    exact compatible_join h x hp (fun t b => hw _ _ b t) z g.val e

include hv hw in
theorem orbital_product (c : ζ.OrbitalClass V) (k : ↥(Z.semisimpleFactors (S \ V))) :
    ∃ d : ζ.SS S, Z.HasSemisimpleClass (Z.domain S) (classProduct h c.val k.val) d.val := by
  obtain ⟨d,i,a,b,ec,ed,hj⟩ := c.property
  refine ⟨⟨_,semisimple_product h hv hw d k⟩,?_⟩
  obtain ⟨y,ek,hy,ht⟩ := k.property
  obtain ⟨x,ex,ey⟩ := GlobalKGroup.exists_restrictPoints h (⟨i,a.val⟩ : G.Points V) y
  obtain ⟨s,es,et⟩ := GlobalKGroup.exists_restrictPoints h (⟨i,b.val⟩ : G.Points V) y
  have hr : jordan x s := by
    apply jordan_join h
    · rw [ex,es]
      exact ⟨i,a.val,b.val,rfl,rfl,hj⟩
    · rw [ey,et]
      exact ⟨y.1,y.2,y.2,rfl,rfl,fun v =>
        ⟨ht v,1,by intro n ρ; simp,Commute.one_right _,by rw [mul_one]⟩⟩
  obtain ⟨j,p,q,rfl,rfl,hpq⟩ := hr
  have hp : p ∈ Z.domain S j := by
    apply CentralAtAllLifts.join h hv (x := ⟨j,p⟩)
    · rw [ey]
      exact hy
    · rw [ex]
      exact a.property
  have hq : q ∈ Z.domain S j := by
    apply CentralAtAllLifts.join h hv (x := ⟨j,q⟩)
    · rw [et]
      exact hy
    · rw [es]
      exact b.property
  refine ⟨j,⟨p,hp⟩,⟨q,hq⟩,?_,?_,hpq⟩
  · refine Eq.trans ?_ (Z.orbit_product h hv ⟨j,p⟩).symm
    rw [ex,ey,ec,ek]
  · refine Eq.trans ?_ (Z.orbit_product h hv ⟨j,q⟩).symm
    change classProduct h d.val k.val = _
    rw [es,et,ed,ek]

end GlobalCentralTorus

namespace CoefficientCase.Enlargement

open GlobalCentralTorus

variable [DecidableEq (Place F)] {A : CoefficientCase.{u,v,w,r} F} (Y : A.Enlargement S)

/-- Pair every original orbital class with each semisimple factor of
central height at all global lifts. -/
def pairSemisimple :
    (A.ζ.OrbitalClass A.V × ↥(A.Z.semisimpleFactors (S \ A.V))) ↪ A.ζ.OrbitalClass S where
  toFun p := ⟨classProduct Y.P.subset p.1.val p.2.val,
    orbital_product Y.P.subset A.T.arch Y.P.stabilizer p.1 p.2⟩
  inj' := by
    intro a b e
    have hc : a.1.val.Nonempty := by
      obtain ⟨_,j,x,_,he,_⟩ := a.1.property
      rw [he]
      exact ⟨_, A.Z.mem_orbit _ j x.val⟩
    have hk : a.2.val.Nonempty := by
      obtain ⟨y,he,_⟩ := a.2.property
      rw [he]
      exact ⟨_, A.Z.mem_orbit (fun _ => ⊤) y.1 y.2⟩
    obtain ⟨h₁,h₂⟩ := classProduct_inj Y.P.subset (d := b.1.val) (l := b.2.val)
      hc hk (congrArg Subtype.val e)
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)

theorem mem_pairSemisimple (c : A.ζ.OrbitalClass A.V)
    (k : ↥(A.Z.semisimpleFactors (S \ A.V))) (x : A.G.Points S) :
    x ∈ (Y.pairSemisimple (c,k)).val ↔ A.G.restrictPoints Y.P.subset x ∈ c.val ∧
      A.G.restrictPoints Finset.sdiff_subset x ∈ k.val := Iff.rfl

end CoefficientCase.Enlargement

end Langlands.Stabilization.Geometric
