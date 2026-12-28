import Langlands.Stabilization.Geometric.RegularOrbitFactors
import Langlands.Stabilization.Geometric.UnramifiedOrbitalRestriction

/-! Assembly of ordinary orbits with compatible central height. -/

noncomputable section
set_option autoImplicit false

open Langlands.Global Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.RegularOrbit

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {ζ : W.Character} {V : Finset (Place F)}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)

/-- Take the indicated coordinate from each of a family of tuples. -/
def combinePoints (x : V → M.Points V) : M.Points V :=
  ⟨fun v => (x v).1 v, fun v => (x v).2 v⟩

theorem compatible_combine (x : V → M.Points V) (h : ∀ v, ζ.Compatible (x v)) :
    ζ.Compatible (combinePoints x) := by
  intro z g e
  have hz : ∏ v : V, (Pi.mulSingle v (z v) : W.Points V) = z :=
    Finset.univ_prod_mulSingle z
  refine (congrArg (ζ.onPlaces V) hz.symm).trans ?_
  rw [map_prod]
  apply Finset.prod_eq_one
  intro v _
  let gv : ((M.localGroup v.val).component ((x v).1 v)).points := g v
  apply h v _ (Function.update 1 v gv)
  funext w
  change rationalPoints.map ((W.localTorus w.val).embed ((x v).1 w))
    ((Pi.mulSingle v (z v) : W.Points V) w) * (x v).2 w =
      (Function.update (1 : M.ComponentPoints V (x v).1) v gv) w * (x v).2 w *
        ((Function.update (1 : M.ComponentPoints V (x v).1) v gv) w)⁻¹
  by_cases hw : w = v
  · subst w
    rw [Pi.mulSingle_eq_same, Function.update_self]
    exact congrFun e v
  · simp [Pi.mulSingle_eq_of_ne hw, Function.update_of_ne hw]

variable {x : M.Points V}

include hV in
private theorem combine_mem (y : V → M.Points V)
    (h : ∀ v, atPlace v x ∈ localOrbit W v (atPlace v (y v))) :
    x ∈ W.orbit (W.domain V) (combinePoints y).1 (combinePoints y).2 := by
  choose z g he using h
  let pack : (∀ v : V, (M.localGroup v.val).toMultipleGroup.points) → M.Points V :=
    fun t => ⟨fun v => (t v).1, fun v => (t v).2⟩
  rw [← W.fullOrbit_eq hV (combinePoints y)]
  exact ⟨z,⟨g,trivial⟩,congrArg pack (funext he)⟩

private theorem domain_of_member {j : M.Indices V} {a : M.ComponentPoints V j}
    (h : x ∈ W.orbit (W.domain V) j a) (hx : x.2 ∈ W.domain V x.1) :
    a ∈ W.domain V j := by
  obtain ⟨z,g,rfl⟩ := h
  have hg : MulAut.conj g.val a ∈ W.domain V j :=
    ((W.domain V j).mul_mem_cancel_left ((centralHeight W).2.2.2 V j z)).mp hx
  have hm := (W.domain V j).mul_mem ((W.domain V j).inv_mem g.property)
    ((W.domain V j).mul_mem hg g.property)
  simpa only [MulAut.conj_apply, inv_mul_cancel_right, inv_mul_cancel_left] using hm

include hV in
/-- Local projections of possibly singular orbits can be combined
whenever the chosen tuple is in the central height domain. -/
theorem assemble_ordinary (c : V → ζ.OrbitalClass V) (hx : x.2 ∈ W.domain V x.1)
    (h : ∀ v, atPlace v x ∈ projection v (c v)) :
    ∃! d : ζ.OrbitalClass V, x ∈ d.val := by
  choose q j a b ea eb part using fun v => (c v).property
  let k : M.Indices V := fun v => j v v
  let A : M.ComponentPoints V k := fun v => (a v).val v
  let B : M.ComponentPoints V k := fun v => (b v).val v
  have hm : x ∈ W.orbit (W.domain V) k A := by
    apply combine_mem hV (fun v => ⟨j v,(a v).val⟩)
    intro v
    have ha : (⟨j v,(a v).val⟩ : M.Points V) ∈ (c v).val := by
      rw [ea v]
      exact W.mem_orbit _ _ _
    exact (projection_eq hV v ha) ▸ h v
  have hA := domain_of_member hm hx
  have hp (v : V) : ((M.localGroup v.val).component (k v)).HasSemisimplePart (A v) (B v) :=
    part v v
  choose t ht _ et using fun v => (hp v).2
  have hB : B ∈ W.domain V k := by
    have he : A = B * t := funext et
    rw [he] at hA
    exact ((W.domain V k).mul_mem_cancel_right (W.unipotent_mem_domain hV k t ht)).mp hA
  have hc : ζ.Compatible (⟨k,B⟩ : M.Points V) := by
    apply compatible_combine (fun v => ⟨j v,(b v).val⟩)
    intro v
    apply GlobalCentralTorus.Character.Compatible.of_mem (s := q v) hV
    rw [eb v]
    exact W.mem_orbit _ _ _
  let s : ζ.SS V := ⟨W.orbit (W.domain V) k B,k,⟨B,hB⟩,rfl,fun v => (hp v).1,
    fun z ⟨g,e⟩ => hc z g.val e⟩
  let d : ζ.OrbitalClass V := ⟨_,s,k,⟨A,hA⟩,⟨B,hB⟩,rfl,rfl,hp⟩
  have hd : x ∈ d.val := hm
  exact ⟨d,hd,fun d' hd' =>
    Subtype.ext ((W.orbit_eq_of_point hd').symm.trans (W.orbit_eq_of_point hd))⟩

/-- The central height condition on a family of projected ordinary orbits. -/
def Joinable (c : V → ζ.OrbitalClass V) : Prop :=
  ∃ x : M.Points V, x.2 ∈ W.domain V x.1 ∧ ∀ v, atPlace v x ∈ projection v (c v)

include hV in
theorem joinable_iff (c : V → ζ.OrbitalClass V) :
    Joinable c ↔ ∃! d : ζ.OrbitalClass V, ∀ v, projection v d = projection v (c v) := by
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨d,hd,hu⟩ := assemble_ordinary hV c hx h
    refine ⟨d,fun v => projection_eq_of_mem hV v ⟨x,hd,rfl⟩ (h v),?_⟩
    intro d' hd'
    apply hu
    exact (mem_iff hV).mpr fun v => (hd' v).symm ▸ h v
  · rintro ⟨d,hd,_⟩
    obtain ⟨_,j,a,_,ha,_⟩ := d.property
    have hm : (⟨j,a.val⟩ : M.Points V) ∈ d.val := by
      rw [ha]
      exact W.mem_orbit _ _ _
    exact ⟨⟨j,a.val⟩,a.property,fun v => (hd v) ▸
      (show atPlace v (⟨j,a.val⟩ : M.Points V) ∈ projection v d from ⟨_,hm,rfl⟩)⟩

end Langlands.Stabilization.Geometric.RegularOrbit
