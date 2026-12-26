import Langlands.Endoscopy.Weighted.DiagramPrimitiveRestriction
import Langlands.Endoscopy.Weighted.WeilInversionSign

/-! # The lattice labels above an indivisible restriction -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient
open Nonstandard DiagramRootSymmetry
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  (hb : T.θ.indexEquiv '' D.simple = D.simple)

/-- Occurrence of the double of a given indivisible restriction. -/
def multiple (r : Roots C) : Prop := ∃ j, ∀ y, diagramRestriction C j y = 2 * r.val y

variable [Fintype D.I]

/-- The lifts of the restriction itself. -/
def lifts (r : Roots C) := Finset.univ.filter fun i => diagramRestriction C i = r.val

/-- The lifts of the double, empty in the reduced case. -/
def doubles (r : Roots C) := Finset.univ.filter fun i => ∀ y, diagramRestriction C i y = 2 * r.val y

@[simp] theorem mem_lifts {i : D.I} {r : Roots C} : i ∈ C.lifts r ↔ diagramRestriction C i = r.val := by
  simp [lifts]

@[simp] theorem mem_doubles {i : D.I} {r : Roots C} :
    i ∈ C.doubles r ↔ ∀ y, diagramRestriction C i y = 2 * r.val y := by simp [doubles]

theorem lifts_eq {i : D.I} {r : Roots C} (h : diagramRestriction C i = r.val) :
    C.lifts r = C.fibre i := by ext; rw [mem_lifts,mem_fibre,h]

theorem doubles_eq {j : D.I} {r : Roots C} (h : ∀ y, diagramRestriction C j y = 2 * r.val y) :
    C.doubles r = C.fibre j := by
  ext i
  rw [mem_doubles,mem_fibre]
  exact ⟨fun he => LinearMap.ext fun y => (he y).trans (h y).symm, fun e y => by rw [e,h]⟩

include hb

theorem lifts_disjoint (r : Roots C) : Disjoint (C.lifts r) (C.doubles r) := by
  apply Finset.disjoint_left.mpr
  intro i hi hi'
  obtain ⟨y,hy⟩ := C.regular_fixed hb
  have hx := C.mem_doubles.mp hi' y
  rw [← C.mem_lifts.mp hi] at hx
  apply hy i
  omega

theorem primitive_fibre (r : Roots C) :
    (Finset.univ.filter fun i => C.primitiveRestriction hb i = r) = C.lifts r ∪ C.doubles r := by
  ext i
  simp [C.primitive_eq hb, Over]

theorem double_labels {r : Roots C} (hm : C.multiple r) :
    (∑ i ∈ C.lifts r, D.datum.root i) = ∑ j ∈ C.doubles r, D.datum.root j ∧
    (∑ i ∈ C.lifts r, D.datum.coroot i) = ∑ j ∈ C.doubles r, D.datum.coroot j := by
  obtain ⟨i,_,hi⟩ := r.property
  obtain ⟨j,hj⟩ := hm
  rw [C.lifts_eq hi, C.doubles_eq hj]
  exact (C.double_sums hb (i := i) (j := j) (by rw [hi]; exact hj)).2

theorem sum_primitive {U : Type*} [AddCommMonoid U] (r : Roots C) (f : D.I → U)
    (h : C.multiple r → ∑ i ∈ C.lifts r, f i = ∑ j ∈ C.doubles r, f j) :
    (∑ i with C.primitiveRestriction hb i = r, f i) =
      WeilInversion.ambient (C.multiple r) • ∑ i ∈ C.lifts r, f i := by
  rw [C.primitive_fibre hb, Finset.sum_union (C.lifts_disjoint hb r), WeilInversion.ambient]
  split
  · next hm => rw [← h hm, two_smul]
  · next hm =>
    have he : C.doubles r = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun i hi => hm ⟨i,C.mem_doubles.mp hi⟩
    rw [he, Finset.sum_empty, add_zero, one_smul]

/-- The sum is taken inside the root lattice so that it can be used on
the torus of the simply connected dual group. -/
theorem primitive_roots (r : Roots C) :
    (∑ i with C.primitiveRestriction hb i = r, D.datum.rootSpanMem ℤ i) =
      WeilInversion.ambient (C.multiple r) • ∑ i ∈ C.lifts r, D.datum.rootSpanMem ℤ i := by
  apply C.sum_primitive hb
  intro hm
  apply Subtype.ext
  rw [Submodule.coe_sum, Submodule.coe_sum]
  exact (C.double_labels hb hm).1

theorem primitive_coroots (r : Roots C) :
    (∑ i with C.primitiveRestriction hb i = r, D.datum.flip.rootSpanMem ℤ i) =
      WeilInversion.ambient (C.multiple r) • ∑ i ∈ C.lifts r, D.datum.flip.rootSpanMem ℤ i := by
  apply C.sum_primitive hb
  intro hm
  apply Subtype.ext
  rw [Submodule.coe_sum, Submodule.coe_sum]
  exact (C.double_labels hb hm).2

variable {U : Type*} [CommMonoid U]

theorem primitive_root_product (r : Roots C) (f : D.datum.rootSpan ℤ →+ Additive U) :
    (∏ i with C.primitiveRestriction hb i = r, (f (D.datum.rootSpanMem ℤ i)).toMul) =
      (f (∑ i ∈ C.lifts r, D.datum.rootSpanMem ℤ i)).toMul ^ WeilInversion.ambient (C.multiple r) := by
  have h := congrArg f (C.primitive_roots hb r)
  rw [map_sum, map_nsmul] at h
  exact congrArg Additive.toMul h

theorem primitive_coroot_product (r : Roots C) (f : D.datum.flip.rootSpan ℤ →+ Additive U) :
    (∏ i with C.primitiveRestriction hb i = r, (f (D.datum.flip.rootSpanMem ℤ i)).toMul) =
      (f (∑ i ∈ C.lifts r, D.datum.flip.rootSpanMem ℤ i)).toMul ^ WeilInversion.ambient (C.multiple r) := by
  have h := congrArg f (C.primitive_coroots hb r)
  rw [map_sum, map_nsmul] at h
  exact congrArg Additive.toMul h

end Langlands.Endoscopy.Weighted.DiagramAmbient
