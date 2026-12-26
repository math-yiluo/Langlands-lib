import Langlands.Endoscopy.Weighted.DiagramDoubleFibre
import Langlands.Endoscopy.Weighted.DiagramRootSymmetry

/-! # Projection from ambient roots to indivisible restrictions -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient
open Nonstandard DiagramRootSymmetry
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  (hb : T.θ.indexEquiv '' D.simple = D.simple)

section
variable [Fintype D.I]

/-- The sum of the Cartan column indexed by `i` on its restriction fibre. -/
def column (i : D.I) : ℤ := ∑ a ∈ C.fibre i, D.datum.pairing a i

include hb

theorem column_bounds (i : D.I) : 0 < C.column i ∧ C.column i ≤ 2 := by
  refine ⟨C.fibre_column_pos hb i, ?_⟩
  have hi : i ∈ C.fibre i := C.mem_fibre.mpr rfl
  rw [column, ← Finset.add_sum_erase _ _ hi, D.datum.pairing_same, add_le_iff_nonpos_right]
  refine Finset.sum_nonpos fun a ha => ?_
  obtain ⟨hne,h⟩ := Finset.mem_erase.mp ha
  exact C.fibre_pairing_nonpos hb (C.mem_fibre.mp h) hne

theorem double_column {i j : D.I}
    (he : ∀ y, diagramRestriction C j y = 2 * diagramRestriction C i y) :
    C.column i = 1 ∧ C.column j = 2 := by
  obtain ⟨a,c,ha,hc,_,_,h⟩ := C.double_fibre_pair hb he
  have eq : C.column j = C.column i + C.column i := by
    calc
      C.column j = D.datum.toLinearMap (∑ b ∈ C.fibre j, D.datum.root b) (D.datum.coroot j) := by
        rw [map_sum, LinearMap.sum_apply]; rfl
      _ = ∑ b ∈ C.fibre i, (D.datum.pairing b a + D.datum.pairing b c) := by
        rw [← (C.double_sums hb he).2.1,h,map_add,map_sum, LinearMap.sum_apply,
          LinearMap.sum_apply, Finset.sum_add_distrib]
        rfl
      _ = C.column i + C.column i := by
        rw [Finset.sum_add_distrib,C.fibre_column_eq hb i (C.mem_fibre.mpr ha),
          C.fibre_column_eq hb i (C.mem_fibre.mpr hc)]
        rfl
  have := C.column_bounds hb i
  have := C.column_bounds hb j
  omega

end

include hb in
theorem indivisible_of_double {i j : D.I}
    (he : ∀ y, diagramRestriction C j y = 2 * diagramRestriction C i y) : ¬DiagramHasHalfRoot C i := by
  let := Fintype.ofFinite D.I
  rintro ⟨a,ha⟩
  have h₁ := (C.double_column hb he).1
  have h₂ := (C.double_column hb (i := a) (j := i) ha).2
  omega

/-- Relation of an ambient root to its indivisible restricted root. -/
def Over (i : D.I) (r : Roots C) : Prop :=
  diagramRestriction C i = r.val ∨ ∀ y, diagramRestriction C i y = 2 * r.val y

theorem over_unique {i : D.I} {r s : Roots C} (hr : C.Over i r) (hs : C.Over i s) : r = s := by
  rcases hr with hr|hr <;> rcases hs with hs|hs
  · exact Subtype.ext (hr.symm.trans hs)
  · obtain ⟨a,ha,ea⟩ := r.property
    obtain ⟨b,_,eb⟩ := s.property
    refine (ha ⟨b, fun y => ?_⟩).elim
    change diagramRestriction C a y = 2 * diagramRestriction C b y
    rw [ea,eb,← hr,hs]
  · obtain ⟨a,ha,ea⟩ := s.property
    obtain ⟨b,_,eb⟩ := r.property
    refine (ha ⟨b, fun y => ?_⟩).elim
    change diagramRestriction C a y = 2 * diagramRestriction C b y
    rw [ea,eb,← hs,hr]
  · apply Subtype.ext
    ext y
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) ((hr y).symm.trans (hs y))

include hb in
theorem exists_over (i : D.I) : ∃ r, C.Over i r := by
  by_cases h : DiagramHasHalfRoot C i
  · obtain ⟨a,ha⟩ := h
    exact ⟨⟨_,a,C.indivisible_of_double hb (i := a) (j := i) ha,rfl⟩,Or.inr ha⟩
  · exact ⟨⟨_,i,h,rfl⟩,Or.inl rfl⟩

/-- Projection onto the indivisible restriction, with the same sign. -/
def primitiveRestriction (hb : T.θ.indexEquiv '' D.simple = D.simple) (i : D.I) : Roots C :=
  (C.exists_over hb i).choose

include hb

theorem primitive_eq {i : D.I} {r : Roots C} : C.primitiveRestriction hb i = r ↔ C.Over i r := by
  have h : C.Over i (C.primitiveRestriction hb i) := (C.exists_over hb i).choose_spec
  exact ⟨fun e => e ▸ h, fun hr => C.over_unique h hr⟩

theorem primitive_single {i : D.I} (h : ¬DiagramHasHalfRoot C i) :
    (C.primitiveRestriction hb i).val = diagramRestriction C i := by
  exact congrArg Subtype.val ((C.primitive_eq hb (r := ⟨_,i,h,rfl⟩)).mpr (Or.inl rfl))

theorem primitive_double {i j : D.I}
    (he : ∀ y, diagramRestriction C j y = 2 * diagramRestriction C i y) :
    (C.primitiveRestriction hb j).val = diagramRestriction C i := by
  exact congrArg Subtype.val ((C.primitive_eq hb
    (r := ⟨_,i,C.indivisible_of_double hb he,rfl⟩)).mpr (Or.inr he))

theorem primitive_surjective : Function.Surjective (C.primitiveRestriction hb) := by
  intro r
  obtain ⟨i,_,h⟩ := r.property
  exact ⟨i,(C.primitive_eq hb).mpr (Or.inl h)⟩

end Langlands.Endoscopy.Weighted.DiagramAmbient
