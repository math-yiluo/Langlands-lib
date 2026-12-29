import Langlands.Stabilization.Geometric.StableProjectionSpace

/-! Completeness of projected regular classes and rational conjugacy in one geometric fibre. -/

noncomputable section
open Langlands.Global Langlands.GroupScheme CategoryTheory _root_.AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.RegularOrbit
open StableShift
variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {ζ : W.Character} {V : Finset (Place F)}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {δ : ζ.RegularStableClass V} {w : V}
    {p q : (M.localGroup w.val).toMultipleGroup.points}

/-- The local condition occurring in `GlobalCentralTorus.RegularModTorus`. -/
def RegularAt (W : GlobalCentralTorus M) (w : V)
    (p : (M.localGroup w.val).toMultipleGroup.points) : Prop :=
  ((M.localGroup w.val).component p.1).StronglyRegular p.2 ∧
  let a : barSpec (AtPlace F w.val) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of (AtPlace F w.val)))) :=
    Over.homMk (barSpec (AtPlace F w.val)).hom
  ∀ t : barSpec (AtPlace F w.val) ⟶ (W.localTorus w.val).Z.toGrp.X,
    IsConj (a ≫ p.2) ((t ≫ ((W.localTorus w.val).embed p.1).hom.hom) * (a ≫ p.2)) → t = 1

theorem Occurs.regular (h : Occurs δ w p) : RegularAt W w p := by
  obtain ⟨c,hc,x,hx,rfl⟩ := h
  exact δ.regular c hc x hx w

theorem Occurs.free (h : Occurs δ w p) : Free (W.localTorus w.val) p := by
  obtain ⟨c,hc,x,hx,rfl⟩ := h
  exact free_at (δ.regular c hc x hx) w

private theorem replace_one (x : M.Points V) (q : (M.localGroup w.val).toMultipleGroup.points) :
    ∃ y : M.Points V, atPlace w y = q ∧ ∀ i, i ≠ w → atPlace i y = atPlace i x := by
  let t : ∀ i : V, (M.localGroup i.val).toMultipleGroup.points :=
    Function.update (fun i => atPlace i x) w q
  refine ⟨⟨fun i => (t i).1,fun i => (t i).2⟩,?_,fun i hi => ?_⟩
  · change t w = q
    exact Function.update_self ..
  change t i = _
  exact Function.update_of_ne hi _ _

set_option maxHeartbeats 800000 in
include hV in
theorem occurs_iff (hp : Occurs δ w p) :
    Occurs δ w q ↔ RegularAt W w q ∧ RelatedAt W w p q := by
  refine ⟨fun h => ⟨h.regular, related_of_occurs hp h⟩, ?_⟩
  rintro ⟨hq,h⟩
  obtain ⟨c,hc,x,hx,rfl⟩ := hp
  obtain ⟨y,hw,he⟩ := replace_one (w := w) x q
  have hr : W.RegularModTorus y := by
    intro i
    change RegularAt W i (atPlace i y)
    by_cases hi : i = w
    · subst i; rwa [hw]
    rw [he i hi]
    exact δ.regular c hc x hx i
  have hs : ∀ i, RelatedAt W i (atPlace i x) (atPlace i y) := by
    intro i
    by_cases hi : i = w
    · subst i; rwa [hw]
    rw [he i hi]
    exact δ.related c hc x hx c hc x hx i
  have hy : y.2 ∈ W.domain V y.1 := domain_across hV (in_domain hx) (fun i => related_symm (hs i))
  obtain ⟨d,hd⟩ := hr.exists_class hy ζ
  exact ⟨d,δ.complete c hc x hx d y hd hs,y,hd,hw⟩

theorem occurs_iff_mem : Occurs δ w p ↔ ∃ a : ↥(factors δ w), p ∈ a.val := by
  constructor
  · rintro ⟨c,hc,hp⟩
    exact ⟨project δ ⟨c,hc⟩ w,hp⟩
  rintro ⟨⟨a,ha⟩,hp⟩
  obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨c,hc,hp⟩

include hV in
theorem factor_eq_orbit {a : ↥(factors δ w)} (hp : p ∈ a.val) :
    a.val = localOrbit W w p := by
  obtain ⟨a,ha⟩ := a
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨x,hx,rfl⟩ := hp
  exact projection_eq hV w hx

/-- Geometric conjugacy before dividing by the central torus. -/
def GeometricAt (w : V) (p q : (M.localGroup w.val).toMultipleGroup.points) : Prop :=
  (M.localGroup w.val).toMultipleGroup.GeometricallyConjugate
    (i := p.1) (j := q.1) p.2 q.2

/-- Rational conjugacy in one component, without a central shift. -/
def RationalAt (w : V) (p q : (M.localGroup w.val).toMultipleGroup.points) : Prop :=
  ∃ g : ((M.localGroup w.val).component p.1).points, q = ⟨p.1, MulAut.conj g p.2⟩

include hV in
theorem exists_geometric (hp : Occurs δ w p) (a : ↥(factors δ w)) :
    ∃ q ∈ a.val, GeometricAt (M := M) w p q := by
  have ha : a.val.Nonempty := by
    obtain ⟨a,ha⟩ := a
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨_,j,x,_,he,_⟩ := c.property
    have hx : (⟨j,x.val⟩ : M.Points V) ∈ c.val := by rw [he]; exact W.mem_orbit _ _ _
    exact ⟨_,_,hx,rfl⟩
  obtain ⟨q,hq⟩ := ha
  obtain ⟨z,hz⟩ := related_of_occurs hp (occurs_iff_mem.mpr ⟨a,hq⟩)
  refine ⟨⟨q.1,rationalPoints.map ((W.localTorus w.val).embed q.1) z * q.2⟩,?_,hz⟩
  rw [factor_eq_orbit hV (a := a) hq]
  exact ⟨z,1,by simp⟩

include hV in
theorem same_factor_iff {a b : ↥(factors δ w)} (hp : p ∈ a.val) (hq : q ∈ b.val)
    (h : GeometricAt (M := M) w p q) : a = b ↔ RationalAt (M := M) w p q := by
  have hf := (show Occurs δ w q from occurs_iff_mem.mpr ⟨b,hq⟩).free
  constructor
  · rintro rfl
    rw [factor_eq_orbit hV (a := a) hp] at hq
    obtain ⟨z,g,rfl⟩ := hq
    have hz := (Rel.of_conj (W.localTorus w.val) p.1 p.2 g z).unique (Rel.one h.symm) hf
    exact ⟨g,by rw [hz,map_one,one_mul]⟩
  rintro ⟨g,rfl⟩
  have hx : (⟨p.1,MulAut.conj g p.2⟩ : (M.localGroup w.val).toMultipleGroup.points) ∈ a.val := by
    rw [factor_eq_orbit hV (a := a) hp]
    exact ⟨1,g,by simp⟩
  exact Subtype.ext ((factor_eq_orbit hV (a := a) hx).trans (factor_eq_orbit hV (a := b) hq).symm)

/-- One representative per rational class in the local regular geometric fibre. -/
structure Representatives (W : GlobalCentralTorus M) (w : V)
    (p : (M.localGroup w.val).toMultipleGroup.points) {J : Type*}
    (x : J → (M.localGroup w.val).toMultipleGroup.points) : Prop where
  regular : ∀ a, RegularAt W w (x a)
  geometric : ∀ a, GeometricAt (M := M) w p (x a)
  covers : ∀ q, RegularAt W w q → GeometricAt (M := M) w p q →
    ∃ a, RationalAt (M := M) w (x a) q
  unique : ∀ a b, RationalAt (M := M) w (x a) (x b) → a = b

theorem GeometricAt.across {r : (M.localGroup w.val).toMultipleGroup.points}
    (h : GeometricAt (M := M) w p q) (k : GeometricAt (M := M) w p r) :
    GeometricAt (M := M) w q r :=
  h.symm.trans k

include hV in
theorem Occurs.of_geometric (hp : Occurs δ w p) (hq : RegularAt W w q)
    (h : GeometricAt (M := M) w p q) : Occurs δ w q :=
  (occurs_iff hV hp).mpr ⟨hq,1,Rel.one (Z := W.localTorus w.val) (x := p) (y := q) h⟩

include hV in
theorem representatives (hp : Occurs δ w p) :
    ∃ x : ↥(factors δ w) → (M.localGroup w.val).toMultipleGroup.points,
      Representatives W w p x ∧ ∀ a, x a ∈ a.val := by
  choose x hx hg using exists_geometric hV hp
  refine ⟨x,⟨fun a => ?_,hg,?_,?_⟩,hx⟩
  · exact (show Occurs δ w (x a) from occurs_iff_mem.mpr ⟨a,hx a⟩).regular
  · intro q hq h
    obtain ⟨a,ha⟩ := occurs_iff_mem.mp (hp.of_geometric hV hq h)
    exact ⟨a,(same_factor_iff hV (hx a) ha ((hg a).across h)).mp rfl⟩
  · exact fun a b => (same_factor_iff hV (hx a) (hx b) ((hg a).across (hg b))).mpr

variable {J : Type*} {x : J → (M.localGroup w.val).toMultipleGroup.points}

include hV in
theorem Representatives.index (hx : Representatives W w p x) (hp : Occurs δ w p) :
    ∃ e : J ≃ ↥(factors δ w), ∀ a, x a ∈ (e a).val := by
  choose j hj using fun a => occurs_iff_mem.mp (hp.of_geometric hV (hx.regular a) (hx.geometric a))
  have hi : Function.Injective j := by
    intro a b hab
    exact hx.unique a b ((same_factor_iff hV (hj a) (hj b)
      ((hx.geometric a).across (hx.geometric b))).mp hab)
  have hs : Function.Surjective j := by
    intro b
    obtain ⟨q,hq,hg⟩ := exists_geometric hV hp b
    have ho : Occurs δ w q := occurs_iff_mem.mpr ⟨b,hq⟩
    obtain ⟨a,ha⟩ := hx.covers q ho.regular hg
    exact ⟨a,(same_factor_iff hV (hj a) hq ((hx.geometric a).across hg)).mpr ha⟩
  exact ⟨Equiv.ofBijective j ⟨hi,hs⟩,hj⟩

end Langlands.Stabilization.Geometric.RegularOrbit
