import Langlands.Stabilization.Geometric.RegularClassAssembly
import Langlands.Stabilization.Geometric.FrameHeights
import Langlands.Stabilization.Geometric.RegularCentralShifts

/-! # Regular stable classes as tuples of local projections -/

noncomputable section

open Langlands.Global Langlands.GroupScheme CategoryTheory _root_.AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.RegularOrbit
variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {ζ : W.Character} {V : Finset (Place F)}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)
    {δ ε : ζ.RegularStableClass V} {w : V} {d : ζ.OrbitalClass V}
    {y : M.Points V} {p : (M.localGroup w.val).toMultipleGroup.points}

theorem related_symm {q : (M.localGroup w.val).toMultipleGroup.points} (h : RelatedAt W w p q) :
    RelatedAt W w q p := by
  obtain ⟨s,hs⟩ := h
  exact ⟨s⁻¹,StableShift.Rel.symm (Z := W.localTorus w.val) (x := p) (y := q) hs⟩

include hV in
/-- A related point occurring in an ordinary orbit can replace a coordinate
of a regular stable class, including a change of local component. -/
theorem projection_of_related (hp : Occurs δ w p) (hy : y ∈ d.val)
    (h : RelatedAt W w p (atPlace w y)) : projection w d ∈ factors δ w := by
  obtain ⟨c,hc,x,hx,rfl⟩ := hp
  let z := combinePoints (fun i => if i = w then y else x)
  have hw : atPlace w z = atPlace w y := by
    change atPlace w (if w = w then y else x) = _
    rw [ite_eq_left rfl]
  have ho (i : V) (hi : i ≠ w) : atPlace i z = atPlace i x := by
    change atPlace i (if i = w then y else x) = _
    rw [ite_eq_right hi]
  have hr (i : V) : RelatedAt W i (atPlace i x) (atPlace i z) := by
    by_cases hi : i = w
    · subst i; rwa [hw]
    rw [ho i hi]
    exact δ.related c hc x hx c hc x hx i
  have hz : z.2 ∈ W.domain V z.1 := domain_across hV (in_domain hx) (fun i => related_symm (hr i))
  obtain ⟨b,hb,_⟩ := assemble_ordinary hV (fun i => if i = w then d else c) hz (by
    intro i
    by_cases hi : i = w
    · subst i
      rw [ite_eq_left rfl,hw]
      exact ⟨_,hy,rfl⟩
    rw [ite_eq_right hi,ho i hi]
    exact ⟨_,hx,rfl⟩)
  exact factor_of_occurs hV hy ⟨b,δ.complete c hc x hx b z hb hr,z,hb,hw⟩

include hV in
theorem equal_of_common_point (hd : Occurs δ w p) (he : Occurs ε w p) :
    factors δ w = factors ε w := by
  have sub {a b : ζ.RegularStableClass V} (ha : Occurs a w p) (hb : Occurs b w p) :
      factors a w ⊆ factors b w := by
    intro q hq
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨_,j,x,_,hx,_⟩ := c.property
    have hy : (⟨j,x.val⟩ : M.Points V) ∈ c.val := by rw [hx]; exact W.mem_orbit _ _ _
    exact projection_of_related hV hb hy (related_of_occurs ha ⟨c,hc,_,hy,rfl⟩)
  exact Finset.Subset.antisymm (sub hd he) (sub he hd)

/-- Local labels are the distinct finite sets of projected ordinary orbits. -/
abbrev StableProjection (ζ : W.Character) (V : Finset (Place F)) (w : V) :=
  ↥(Set.range fun δ : ζ.RegularStableClass V => factors δ w)

def componentsOf (δ : ζ.RegularStableClass V) (w : V) : StableProjection ζ V w :=
  ⟨factors δ w,δ,rfl⟩

/-- One tuple in the indicated local sets must satisfy the global height equation. -/
def Joint (r : ∀ w : V, StableProjection ζ V w) : Prop :=
  ∃ x : M.Points V, x.2 ∈ W.domain V x.1 ∧ ∀ w, ∃ q ∈ (r w).val, atPlace w x ∈ q

theorem joint_components (δ : ζ.RegularStableClass V) : Joint (componentsOf δ) := by
  obtain ⟨c,hc⟩ := δ.nonempty
  obtain ⟨_,j,x,_,hx,_⟩ := c.property
  have hy : (⟨j,x.val⟩ : M.Points V) ∈ c.val := by rw [hx]; exact W.mem_orbit _ _ _
  exact ⟨_,in_domain hy,fun w => ⟨_,(project δ ⟨c,hc⟩ w).property,_,hy,rfl⟩⟩

theorem joint_iff (t : V → ζ.RegularStableClass V) :
    Joint (fun w => componentsOf (t w) w) ↔ MeetsHeight t := by
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨x,hx,fun w => ?_⟩
    obtain ⟨q,hq,hu⟩ := h w
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨b,hb,hu⟩
  · rintro ⟨x,hx,h⟩
    refine ⟨x,hx,fun w => ?_⟩
    obtain ⟨b,hb,hu⟩ := h w
    exact ⟨_,(project (t w) ⟨b,hb⟩ w).property,hu⟩

include hV in
theorem joint_surjective (r : ∀ w : V, StableProjection ζ V w) (hr : Joint r) :
    ∃ δ, componentsOf δ = r := by
  choose t ht using fun w => (r w).property
  have he : (fun w => componentsOf (t w) w) = r := funext fun w => Subtype.ext (ht w)
  obtain ⟨c,hc⟩ := mixed_nonempty hV t ((joint_iff t).mp (he.symm ▸ hr))
  let S := mixed_finite hV t
  let b : ζ.RegularStableClass V := {
    orbits := S.toFinset
    nonempty := ⟨c,S.mem_toFinset.mpr hc⟩
    regular := fun _ hd _ hx => mixed_regular t (S.mem_toFinset.mp hd) hx
    related := fun _ hd _ hx _ hf _ hy =>
      mixed_related t (S.mem_toFinset.mp hd) hx (S.mem_toFinset.mp hf) hy
    complete := fun _ hd _ hx _ _ hy h => S.mem_toFinset.mpr fun i =>
      projection_of_related hV (occurs_of_factor ((S.mem_toFinset.mp hd) i) hx) hy (h i) }
  obtain ⟨_,j,x,_,hx,_⟩ := c.property
  have hy : (⟨j,x.val⟩ : M.Points V) ∈ c.val := by rw [hx]; exact W.mem_orbit _ _ _
  refine ⟨b,funext fun w => Subtype.ext ?_⟩
  exact (equal_of_common_point (δ := b) hV ⟨c,S.mem_toFinset.mpr hc,_,hy,rfl⟩
    (occurs_of_factor (hc w) hy)).trans (ht w)

def projectionEquiv (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) :
    ζ.RegularStableClass V ≃ {r : ∀ w : V, StableProjection ζ V w // Joint r} :=
  Equiv.ofBijective (fun δ => ⟨componentsOf δ,joint_components δ⟩) (by
    constructor
    · intro δ ε e
      exact eq_of_factors fun w => congrArg Subtype.val (congrFun (congrArg Subtype.val e) w)
    · rintro ⟨r,hr⟩
      obtain ⟨δ,hδ⟩ := joint_surjective hV r hr
      exact ⟨δ,Subtype.ext hδ⟩)

include hV in
theorem Joint.in_domain {r : ∀ w : V, StableProjection ζ V w} (hr : Joint r)
    {x : M.Points V} (hx : ∀ w, ∃ q ∈ (r w).val, atPlace w x ∈ q) :
    x.2 ∈ W.domain V x.1 := by
  obtain ⟨y,hy,hs⟩ := hr
  apply domain_across hV (x := x) (y := y) hy
  intro w
  change RelatedAt W w (atPlace w x) (atPlace w y)
  obtain ⟨δ,hδ⟩ := (r w).property
  have occ (p : (M.localGroup w.val).toMultipleGroup.points) (h : ∃ q ∈ (r w).val, p ∈ q) :
      Occurs δ w p := by
    rw [← hδ] at h
    obtain ⟨q,hq,hp⟩ := h
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨c,hc,hp⟩
  exact related_of_occurs (occ (atPlace w x) (hx w)) (occ (atPlace w y) (hs w))

theorem projectionEquiv_symm (r : ∀ w : V, StableProjection ζ V w) (hr : Joint r) (v : V) :
    factors ((projectionEquiv hV).symm ⟨r,hr⟩) v = (r v).val :=
  congrArg (fun q : {s : ∀ w : V, StableProjection ζ V w // Joint s} => (q.val v).val)
    ((projectionEquiv hV).apply_symm_apply ⟨r,hr⟩)

end Langlands.Stabilization.Geometric.RegularOrbit
