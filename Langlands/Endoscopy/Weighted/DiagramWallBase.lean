import Langlands.Endoscopy.Weighted.DiagramChamberLift
import Langlands.LinearAlgebra.RootDatumFaceTransport

/-! # The simple roots above a wall of the restricted system -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramRootSymmetry.AdjacentChamber
open Nonstandard Langlands.LinearAlgebra.RootDatumFaceTransport
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ} {h : Λ} {i : a.Pos}
  (w : a.AdjacentChamber h i) (hb : T.θ.indexEquiv '' D.simple = D.simple)

private theorem smaller (r : Roots C) (hr : 0 < r.val w.y) (hl : r.val w.y < i.val.val w.y) :
    0 ≤ r.val (a.act h w.y) := by
  by_cases hp : a.positive r.val
  · let j : a.Pos := ⟨r,hp⟩
    have hne : j ≠ i := by
      intro he
      exact hl.ne (congrArg (fun x : a.Pos => x.val.val w.y) he)
    exact not_lt.mp fun hn => hr.not_gt ((w.same j hne).mp hn)
  · let j : a.Pos := ⟨a.orientation.opp r,(a.orientation.flip r).mpr hp⟩
    have H (y) : j.val.val y = -r.val y := rfl
    have hn : j.val.val w.y < 0 := by rw [H]; exact neg_neg_of_pos hr
    have hne : j ≠ i := by intro e; rw [e] at hn; exact w.positive.not_gt hn
    have ht := (w.same j hne).mpr hn
    rw [H,neg_lt_zero] at ht
    exact ht.le

include hb in
private theorem absolute_smaller (j : D.I) (hj : 0 < diagramRestriction C j w.y)
    (hl : diagramRestriction C j w.y < i.val.val w.y) :
    0 ≤ diagramRestriction C j (a.act h w.y) := by
  let r := C.primitiveRestriction hb j
  rcases (C.primitive_eq hb (i := j) (r := r)).mp rfl with e|e
  · rw [e] at hj hl ⊢
    exact w.smaller r hj hl
  · rw [e] at hj hl ⊢
    have := w.smaller r (by omega) (by omega)
    omega

include hb in
theorem absolute_regular (j : D.I) : diagramRestriction C j w.y ≠ 0 := by
  let r := C.primitiveRestriction hb j
  have hr : r.val w.y ≠ 0 := by
    have h := w.regular (a.orientation.select r)
    unfold RootOrientation.select at h
    split at h
    · exact h
    · change (-r.val) w.y ≠ 0 at h
      rwa [LinearMap.neg_apply,neg_ne_zero] at h
  rcases (C.primitive_eq hb (i := j) (r := r)).mp rfl with e|e
  · rwa [e]
  · rw [e]; exact mul_ne_zero (by decide) hr

include hb in
/-- A base for the absolute diagram in the chamber given by `w.y`. -/
theorem absolute_base : ∃ b : D.datum.Base, ∀ j, b.IsPos j ↔ 0 < diagramRestriction C j w.y := by
  obtain ⟨v,hv⟩ := AbsoluteWord.orient D D.base (D.datum.flip.toLinearMap (C.g w.y))
    (w.absolute_regular hb)
  refine ⟨D.base.map v.val.symm,fun j => ?_⟩
  have he := isPos_map_iff v.val.symm D.base (v.val.indexEquiv j)
  rw [show v.val.symm.indexEquiv (v.val.indexEquiv j) = j from v.val.indexEquiv.symm_apply_apply _] at he
  exact he.trans (hv j)

variable {b : D.datum.Base} (hs : ∀ j, b.IsPos j ↔ 0 < diagramRestriction C j w.y)

include hb hs in
/-- Every absolute lift of the indivisible wall root is simple. -/
theorem simple {j : D.I} (hj : diagramRestriction C j = i.val.val) : j ∈ b.support := by
  rw [b.mem_support_iff_positive_indecomposable D.datum j]
  refine ⟨(hs j).mpr (by rw [hj]; exact w.positive),?_⟩
  intro k l hk hl he
  have e (y) : i.val.val y = diagramRestriction C k y + diagramRestriction C l y := by
    rw [← hj]
    change D.datum.toLinearMap (D.datum.root j) (C.g y) = _
    rw [he,map_add,LinearMap.add_apply]
    rfl
  have hk' := (hs k).mp hk
  have hl' := (hs l).mp hl
  have h₀ := e w.y
  have h₁ := e (a.act h w.y)
  rw [w.reverse] at h₁
  have := w.absolute_smaller hb k hk' (by omega)
  have := w.absolute_smaller hb l hl' (by omega)
  omega

include hb hs in
/-- Over this ray, a root is simple exactly when the restriction is single. -/
theorem simple_iff {j : D.I} (hj : C.Over j i.val) :
    j ∈ b.support ↔ diagramRestriction C j = i.val.val := by
  refine ⟨fun h => ?_,w.simple hb hs⟩
  rcases hj with e|e
  · exact e
  obtain ⟨k,_,hk⟩ := i.val.property
  obtain ⟨l,m,hl,hm,_,he,_⟩ := C.double_fibre_pair hb (i := k) (j := j) (by rw [hk]; exact e)
  apply False.elim
  exact ((b.mem_support_iff_positive_indecomposable D.datum j).mp h).2 l m
    ((hs l).mpr (by rw [hl,hk]; exact w.positive)) ((hs m).mpr (by rw [hm,hk]; exact w.positive)) he

section Coordinates
open Multiplicative
variable {J X Y : Type} [AddCommGroup X] [AddCommGroup Y] {Q : RootDatum J X Y}
  {O K : Type} [CommGroup K]

/-- Prescribe values on a subset of the simple roots and extend by one
on the other basis elements of the adjoint character lattice. -/
def simpleCoordinates (c : Q.Base) (k : O → J) :
    (O → K) →* (Multiplicative (Q.rootSpan ℤ) →* K) := by
  let e := Function.ExtendByOne.hom K k
  let L := fun t => c.toWeightBasisInt.constr ℤ (fun l => Additive.ofMul (e t l.val))
  refine MonoidHom.mk' (fun t => AddMonoidHom.toMultiplicativeLeft (L t).toAddMonoidHom) ?_
  intro t u
  have he : L (t * u) = L t + L u := by
    apply c.toWeightBasisInt.ext
    intro l
    simp only [L,LinearMap.add_apply,Module.Basis.constr_basis,map_mul,Pi.mul_apply]
    rfl
  rw [he]
  rfl

theorem simpleCoordinates_apply (c : Q.Base) {k : O → J} (hk : Function.Injective k)
    (hs : ∀ o, k o ∈ c.support) (t : O → K) (o : O) :
    simpleCoordinates c k t (ofAdd (Q.rootSpanMem ℤ (k o))) = t o := by
  have he : Q.rootSpanMem ℤ (k o) = c.toWeightBasisInt ⟨k o,hs o⟩ := by ext; simp
  rw [he]
  change (c.toWeightBasisInt.constr ℤ (fun l => Additive.ofMul (Function.extend k t 1 l.val))
    (c.toWeightBasisInt ⟨k o,hs o⟩)).toMul = _
  rw [Module.Basis.constr_basis,hk.extend_apply]
  rfl

variable (k : O → D.I)

def rootSection (w : a.AdjacentChamber h i) (hb : T.θ.indexEquiv '' D.simple = D.simple)
    (k : O → D.I) : (O → K) →* (Multiplicative (D.datum.rootSpan ℤ) →* K) :=
  simpleCoordinates (w.absolute_base hb).choose k

def corootSection (w : a.AdjacentChamber h i) (hb : T.θ.indexEquiv '' D.simple = D.simple)
    (k : O → D.I) : (O → K) →* (Multiplicative (D.datum.flip.rootSpan ℤ) →* K) :=
  simpleCoordinates (w.absolute_base hb).choose.flip k

variable {k} (hk : Function.Injective k) (hl : ∀ o, diagramRestriction C (k o) = i.val.val)
include hk hl

theorem rootSection_apply (t : O → K) (o : O) :
    w.rootSection hb k t (ofAdd (D.datum.rootSpanMem ℤ (k o))) = t o :=
  simpleCoordinates_apply _ hk (fun l => w.simple hb (w.absolute_base hb).choose_spec (hl l)) t o

theorem corootSection_apply (t : O → K) (o : O) :
    w.corootSection hb k t (ofAdd (D.datum.flip.rootSpanMem ℤ (k o))) = t o :=
  simpleCoordinates_apply (w.absolute_base hb).choose.flip hk
    (fun l => w.simple hb (w.absolute_base hb).choose_spec (hl l)) t o

end Coordinates

end Langlands.Endoscopy.Weighted.DiagramRootSymmetry.AdjacentChamber
