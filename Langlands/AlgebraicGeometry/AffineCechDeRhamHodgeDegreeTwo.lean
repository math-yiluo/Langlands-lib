import Langlands.AlgebraicGeometry.AffineCechDeRhamH2
import Langlands.AlgebraicGeometry.AffineCechDeRhamStructureH1

/-! # The overlap form of a degree-two class in the first Hodge step -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (U : Scheme.AffineOpenCover.{u} X) [Smooth f] [IsSeparated f] [Finite U.I₀]

/-- If the degree-one Hodge projection is surjective, the derivative of any
function one-cocycle is a Čech boundary of one-forms. -/
theorem exists_form_primitive_of_toStructureH1_surjective
    (hsurj : Function.Surjective (toStructureH1 f U)) (a : structureCocycles f U) :
    ∃ b : Cochains U (oneForms f) 0,
      cechD U (oneForms f) 0 b = cochainMap U (exteriorD0 f) 1 a.val := by
  obtain ⟨x, hx⟩ := hsurj ((structureBoundaries f U).mkQ a)
  obtain ⟨z, rfl⟩ := (boundaries f U).mkQ_surjective x
  rw [toStructureH1_class] at hx
  have hmem : forgetFormsCocycle f U z - a ∈ structureBoundaries f U :=
    (Submodule.Quotient.eq _).mp hx
  obtain ⟨t, ht⟩ := hmem
  have ht' : cechD U (functions f) 0 t = z.val.1 - a.val :=
    congrArg Subtype.val ht
  have hz := z.property
  change D1 f U z.val = 0 at hz
  have hb : cechD U (oneForms f) 0 z.val.2 = cochainMap U (exteriorD0 f) 1 z.val.1 :=
    sub_eq_zero.mp (congrArg (fun p : C2 f U => p.2.1) hz)
  refine ⟨z.val.2 - cochainMap U (exteriorD0 f) 0 t, ?_⟩
  rw [map_sub, cechD_cochainMap, hb, ht', map_sub, sub_sub_cancel]

omit [Smooth f] [IsSeparated f] [Finite U.I₀] in
/-- The overlap one-form of a degree-two cocycle with zero function component
is Čech-closed. -/
lemma cechD_overlapForms_of_fst_zero (x : cocyclesTwo f U) (hx : x.val.1 = 0) :
    cechD U (oneForms f) 1 x.val.2.1 = 0 := by
  have h := ((mem_cocyclesTwo_iff f U x.val).mp x.property).2.1
  rwa [hx, map_zero, add_zero] at h

omit [Smooth f] [IsSeparated f] [Finite U.I₀] in
/-- The degree-two cocycles with zero function component. They are the
representatives of positive form degree. -/
def positiveFormCocyclesTwo : Submodule R (cocyclesTwo f U) :=
  LinearMap.ker ((LinearMap.fst R (Cochains U (functions f) 2)
    (Cochains U (oneForms f) 1 × Cochains U (twoForms f) 0)).comp (cocyclesTwo f U).subtype)

omit [Smooth f] [IsSeparated f] [Finite U.I₀] in
lemma mem_positiveFormCocyclesTwo_iff (x : cocyclesTwo f U) :
    x ∈ positiveFormCocyclesTwo f U ↔ x.val.1 = 0 :=
  Iff.rfl

omit [Smooth f] [IsSeparated f] [Finite U.I₀] in
/-- The overlap one-form of a degree-two cocycle of positive form degree, as a
Čech one-cocycle of one-forms. -/
def overlapFormCocycle :
    positiveFormCocyclesTwo f U →ₗ[R] LinearMap.ker (cechD U (oneForms f) 1) where
  toFun x := ⟨x.val.val.2.1, cechD_overlapForms_of_fst_zero f U x.val x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Smooth f] [IsSeparated f] [Finite U.I₀] in
@[simp]
lemma overlapFormCocycle_coe (x : positiveFormCocyclesTwo f U) :
    (overlapFormCocycle f U x : Cochains U (oneForms f) 1) = x.val.val.2.1 :=
  rfl

/-- Equal degree-two classes represented with zero function component have the
same overlap form modulo Čech boundaries if the first Hodge projection is
surjective. -/
theorem exists_form_boundary_of_eq_degreeTwo_class
    (hsurj : Function.Surjective (toStructureH1 f U))
    (x y : cocyclesTwo f U) (hx : x.val.1 = 0) (hy : y.val.1 = 0)
    (h : (boundariesTwo f U).mkQ x = (boundariesTwo f U).mkQ y) :
    ∃ b : Cochains U (oneForms f) 0, cechD U (oneForms f) 0 b = x.val.2.1 - y.val.2.1 := by
  obtain ⟨z, hz⟩ := (mk_eq_mk_iff f U x y).mp h
  have ha := congrArg (fun p : C2 f U => p.1) hz
  change cechD U (functions f) 1 z.1 = x.val.1 - y.val.1 at ha
  rw [hx, hy, sub_zero] at ha
  obtain ⟨c, hc⟩ := exists_form_primitive_of_toStructureH1_surjective f U hsurj ⟨z.1, ha⟩
  have hz' : cechD U (oneForms f) 0 z.2 - cochainMap U (exteriorD0 f) 1 z.1 =
      x.val.2.1 - y.val.2.1 :=
    congrArg (fun p : C2 f U => p.2.1) hz
  refine ⟨z.2 - c, ?_⟩
  exact (map_sub (cechD U (oneForms f) 0) z.2 c).trans
    ((congrArg (cechD U (oneForms f) 0 z.2 - ·) hc).trans hz')

end Langlands.AlgebraicGeometry.AffineCechDeRham
