import Langlands.Stabilization.Geometric.OrbitalAssembly
import Langlands.Stabilization.Geometric.RegularOrbitLevels

/-! Recombination of regular stable classes on a single component. -/

noncomputable section
set_option autoImplicit false

open Langlands.Global Langlands.GroupScheme CategoryTheory _root_.AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.RegularOrbit

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {ζ : W.Character} {V : Finset (Place F)}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {c d : ζ.OrbitalClass V} {x y : M.Points V}

def Occurs (δ : ζ.RegularStableClass V) (w : V)
    (p : (M.localGroup w.val).toMultipleGroup.points) : Prop :=
  ∃ b ∈ δ.orbits, p ∈ projection w b

def RelatedAt (W : GlobalCentralTorus M) (w : V)
    (p q : (M.localGroup w.val).toMultipleGroup.points) : Prop :=
  ∃ t : W.LocalPoints w.val, (M.localGroup w.val).toMultipleGroup.GeometricallyConjugate
    (i := p.1) (j := q.1) p.2 (rationalPoints.map ((W.localTorus w.val).embed q.1) t * q.2)

variable {δ ε : ζ.RegularStableClass V} {w : V}

theorem related_of_occurs {p q : (M.localGroup w.val).toMultipleGroup.points}
    (hp : Occurs δ w p) (hq : Occurs δ w q) : RelatedAt W w p q := by
  obtain ⟨b,hb,u,hu,rfl⟩ := hp
  obtain ⟨a,ha,v,hv,rfl⟩ := hq
  exact δ.related b hb u hu a ha v hv w

theorem occurs_of_factor (hc : projection w c ∈ factors δ w) (hx : x ∈ c.val) :
    Occurs δ w (atPlace w x) := by
  obtain ⟨b,hb,e⟩ := Finset.mem_image.mp hc
  exact ⟨b,hb,e.symm ▸ (show atPlace w x ∈ projection w c from ⟨x,hx,rfl⟩)⟩

include hV in
theorem factor_of_occurs (hx : x ∈ c.val) (h : Occurs δ w (atPlace w x)) :
    projection w c ∈ factors δ w := by
  obtain ⟨b,hb,hp⟩ := h
  exact Finset.mem_image.mpr ⟨b,hb,projection_eq_of_mem hV w hp ⟨_,hx,rfl⟩⟩

include hV in
private theorem domain_transfer (he : x.1 = y.1) (hx : x.2 ∈ W.domain V x.1)
    (h : W.StableRelated x y) : y.2 ∈ W.domain V y.1 := by
  obtain ⟨j,x⟩ := x
  obtain ⟨k,y⟩ := y
  change j = k at he
  subst k
  obtain ⟨i,rfl⟩ : ∃ i, M.indices V i = j := M.onto V j
  change x ∈ W.domain V (M.indices V i) at hx
  change y ∈ W.domain V (M.indices V i)
  rw [W.domain_indices hV, W.mem_componentDomain_iff, M.height_eq_sumHeight] at hx ⊢
  unfold sumHeight at hx ⊢
  rw [map_sum] at hx ⊢
  refine Eq.trans ?_ hx
  apply Finset.sum_congr rfl
  intro v _
  obtain ⟨z,hz⟩ := h v
  exact (stable_level i v (x v) (y v) z hz).symm

include hV in
/-- A related point of any ordinary class in the same local component
occurs in the projected stable sum. -/
theorem local_complete (hx : x ∈ c.val) (hc : c ∈ δ.orbits) (hy : y ∈ d.val)
    (he : x.1 w = y.1 w) (h : RelatedAt W w (atPlace w x) (atPlace w y)) :
    projection w d ∈ factors δ w := by
  let z := combinePoints (fun i => if i = w then y else x)
  have hw : atPlace w z = atPlace w y := by
    change atPlace w (if w = w then y else x) = _
    rw [ite_eq_left rfl]
  have ho (i : V) (hi : i ≠ w) : atPlace i z = atPlace i x := by
    change atPlace i (if i = w then y else x) = _
    rw [ite_eq_right hi]
  have hr : W.StableRelated x z := by
    intro i
    change RelatedAt W i (atPlace i x) (atPlace i z)
    by_cases hi : i = w
    · subst i
      rwa [hw]
    · rw [ho i hi]
      exact δ.related c hc x hx c hc x hx i
  have hj : x.1 = z.1 := by
    funext i
    by_cases hi : i = w
    · subst i
      exact he.trans (congrArg Sigma.fst hw).symm
    · exact (congrArg Sigma.fst (ho i hi)).symm
  have hd := domain_transfer hV hj (in_domain hx) hr
  have hp (i : V) : atPlace i z ∈ projection i (if i = w then d else c) := by
    by_cases hi : i = w
    · subst i
      rw [ite_eq_left rfl, hw]
      exact ⟨_,hy,rfl⟩
    · rw [ite_eq_right hi,ho i hi]
      exact ⟨_,hx,rfl⟩
  obtain ⟨b,hb,_⟩ := assemble_ordinary hV _ hd hp
  exact factor_of_occurs hV hy ⟨b,δ.complete c hc x hx b z hb hr,z,hb,hw⟩

variable [Subsingleton M.Index]

private theorem indices_eq (i j : M.Indices V) : i = j := by
  obtain ⟨a,ha⟩ := M.onto V i
  obtain ⟨b,hb⟩ := M.onto V j
  exact ha.symm.trans ((congrArg (M.indices V) (Subsingleton.elim a b)).trans hb)

include hV in
theorem saturated (hx : Occurs δ w (atPlace w x)) (hy : y ∈ d.val)
    (h : RelatedAt W w (atPlace w x) (atPlace w y)) : projection w d ∈ factors δ w := by
  obtain ⟨b,hb,t,ht,he⟩ := hx
  apply local_complete hV ht hb hy (congrFun (indices_eq t.1 y.1) w)
  rwa [he]

include hV in
theorem factors_subset (hx : Occurs δ w (atPlace w x)) (hx' : Occurs ε w (atPlace w x)) :
    factors δ w ⊆ factors ε w := by
  intro p hp
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨_,j,a,_,ha,_⟩ := d.property
  have hy : (⟨j,a.val⟩ : M.Points V) ∈ d.val := by
    rw [ha]
    exact W.mem_orbit _ _ _
  exact saturated hV hx' hy (related_of_occurs hx ⟨d,hd,_,hy,rfl⟩)

include hV in
theorem factors_eq (hx : Occurs δ w (atPlace w x)) (hx' : Occurs ε w (atPlace w x)) :
    factors δ w = factors ε w :=
  Finset.Subset.antisymm (factors_subset hV hx hx') (factors_subset hV hx' hx)

variable (t : V → ζ.RegularStableClass V)

/-- Ordinary orbits with the specified regular stable projection at every place. -/
def mixedOrbits : Set (ζ.OrbitalClass V) :=
  {b | ∀ v, projection v b ∈ factors (t v) v}

omit [Subsingleton M.Index] in
include hV in
theorem mixed_finite : (mixedOrbits t).Finite := by
  let code : ↥(mixedOrbits t) → ∀ v, ↥(factors (t v) v) :=
    fun b v => ⟨projection v b.val,b.property v⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective code
  intro a b he
  apply Subtype.ext
  apply Subtype.ext
  ext z
  rw [mem_iff hV, mem_iff hV]
  exact forall_congr' fun v => by
    have hp : projection v a.val = projection v b.val := congrArg Subtype.val (congrFun he v)
    rw [hp]

omit [Subsingleton M.Index] in
theorem mixed_regular (hc : c ∈ mixedOrbits t) (hx : x ∈ c.val) : W.RegularModTorus x := by
  intro v
  obtain ⟨b,hb,u,hu,he⟩ := occurs_of_factor (hc v) hx
  let P (p : (M.localGroup v.val).toMultipleGroup.points) : Prop :=
    ((M.localGroup v.val).component p.1).StronglyRegular p.2 ∧
    let a : barSpec (AtPlace F v.val) ⟶ Over.mk (𝟙 (Spec (CommRingCat.of (AtPlace F v.val)))) :=
      Over.homMk (barSpec (AtPlace F v.val)).hom
    ∀ z : barSpec (AtPlace F v.val) ⟶ (W.localTorus v.val).Z.toGrp.X,
      IsConj (a ≫ p.2)
        ((z ≫ ((W.localTorus v.val).embed p.1).hom.hom) * (a ≫ p.2)) → z = 1
  exact (congrArg P he).mp ((t v).regular b hb u hu v)

omit [Subsingleton M.Index] in
theorem mixed_related (hc : c ∈ mixedOrbits t) (hx : x ∈ c.val)
    (hd : d ∈ mixedOrbits t) (hy : y ∈ d.val) : W.StableRelated x y := by
  intro v
  change RelatedAt W v (atPlace v x) (atPlace v y)
  exact related_of_occurs (occurs_of_factor (hc v) hx) (occurs_of_factor (hd v) hy)

include hV in
theorem mixed_complete (hc : c ∈ mixedOrbits t) (hx : x ∈ c.val)
    (hy : y ∈ d.val) (h : W.StableRelated x y) : d ∈ mixedOrbits t :=
  fun v => saturated hV (occurs_of_factor (hc v) hx) hy (h v)

/-- A common point of the prescribed projections on the central height domain. -/
def MeetsHeight : Prop :=
  ∃ z : M.Points V, z.2 ∈ W.domain V z.1 ∧ ∀ v, Occurs (t v) v (atPlace v z)

omit [Subsingleton M.Index] in
include hV in
theorem mixed_nonempty (h : MeetsHeight t) : (mixedOrbits t).Nonempty := by
  obtain ⟨z,hz,hs⟩ := h
  choose b hmem hb using hs
  obtain ⟨d,hd,_⟩ := assemble_ordinary hV b hz hb
  exact ⟨d,fun v => factor_of_occurs hV hd ⟨b v,hmem v,hb v⟩⟩

/-- Recombine the prescribed projections into a regular stable class. -/
def recombine (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (h : MeetsHeight t) :
    ζ.RegularStableClass V where
  orbits := (mixed_finite hV t).toFinset
  nonempty := by
    obtain ⟨b,hb⟩ := mixed_nonempty hV t h
    exact ⟨b,(mixed_finite hV t).mem_toFinset.mpr hb⟩
  regular _ hc _ hx := mixed_regular t ((mixed_finite hV t).mem_toFinset.mp hc) hx
  related _ hc _ hx _ hd _ hy := mixed_related t ((mixed_finite hV t).mem_toFinset.mp hc) hx
    ((mixed_finite hV t).mem_toFinset.mp hd) hy
  complete _ hc _ hx _ _ hy hr := (mixed_finite hV t).mem_toFinset.mpr
    (mixed_complete hV t ((mixed_finite hV t).mem_toFinset.mp hc) hx hy hr)

theorem recombine_factors (h : MeetsHeight t) (v : V) :
    factors (recombine t hV h) v = factors (t v) v := by
  obtain ⟨b,hb⟩ := (recombine t hV h).nonempty
  have hm : b ∈ mixedOrbits t := (mixed_finite hV t).mem_toFinset.mp hb
  obtain ⟨_,j,a,_,ha,_⟩ := b.property
  have hu : (⟨j,a.val⟩ : M.Points V) ∈ b.val := by
    rw [ha]
    exact W.mem_orbit _ _ _
  exact factors_eq hV ⟨b,hb,_,hu,rfl⟩ (occurs_of_factor (hm v) hu)

omit [Subsingleton M.Index] in
theorem mem_of_projections (hc : ∀ v, projection v c ∈ factors δ v) : c ∈ δ.orbits := by
  obtain ⟨_,j,a,_,ha,_⟩ := c.property
  have hx : (⟨j,a.val⟩ : M.Points V) ∈ c.val := by
    rw [ha]
    exact W.mem_orbit _ _ _
  obtain ⟨b,hb,_⟩ := assemble δ (in_domain hx) (fun v => occurs_of_factor (hc v) hx)
  have e : c = b.val := Subtype.ext ((W.orbit_eq_of_point hx).symm.trans (W.orbit_eq_of_point hb))
  exact e.symm ▸ b.property

omit [Subsingleton M.Index] in
theorem eq_of_factors (h : ∀ v, factors δ v = factors ε v) : δ = ε := by
  have he : δ.orbits = ε.orbits := by
    ext b
    constructor
    · exact fun hb => mem_of_projections fun v => (h v) ▸ (project δ ⟨b,hb⟩ v).property
    · exact fun hb => mem_of_projections fun v => (h v).symm ▸ (project ε ⟨b,hb⟩ v).property
  cases δ
  cases ε
  congr

include hV in
theorem recombine_iff :
    MeetsHeight t ↔ ∃! b : ζ.RegularStableClass V, ∀ v, factors b v = factors (t v) v := by
  constructor
  · intro h
    exact ⟨recombine t hV h,recombine_factors hV t h,fun b hb =>
      eq_of_factors fun v => (hb v).trans (recombine_factors hV t h v).symm⟩
  · rintro ⟨b,hb,_⟩
    obtain ⟨d,hd⟩ := b.nonempty
    obtain ⟨_,j,a,_,ha,_⟩ := d.property
    have hx : (⟨j,a.val⟩ : M.Points V) ∈ d.val := by
      rw [ha]
      exact W.mem_orbit _ _ _
    refine ⟨_,in_domain hx,fun v => occurs_of_factor ?_ hx⟩
    rw [← hb v]
    exact (project b ⟨d,hd⟩ v).property

end Langlands.Stabilization.Geometric.RegularOrbit
