import Langlands.GroupScheme.Descent.SchemeSolutionSections

/-! # Descent of compatible sections through an fpqc cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

namespace Langlands.GroupScheme.Descent.SchemeSolution

variable {B S : Scheme.{u}} {p : S ⟶ B} {G : GroupScheme S} {D : Datum p G}
  (s : SchemeSolution D) [Flat p] [Surjective p] [QuasiCompact p]

/-- Sections of a scheme solution are determined by their pullbacks. -/
theorem fpqcLocalSection_injective (U : Over B) :
    Function.Injective (s.localSection (U := U)) := by
  intro f g h
  exact (Over.pullback p).map_injective ((cancel_mono s.iso.hom).mp h)

omit [Flat p] [Surjective p] [QuasiCompact p] in
private theorem fpqcInvariant_section {U : Over B}
    (x : sectionSubgroup (D := D) U) {Z : Scheme.{u}}
    (a b : Z ⟶ ((Over.pullback p).obj U).left)
    (hab : a ≫ pullback.fst U.hom p = b ≫ pullback.fst U.hom p) :
    a ≫ x.val.left ≫ s.proj = b ≫ x.val.left ≫ s.proj := by
  have h := (s.sectionTransport_eq_iff _ _ _ _ _).mp (x.property _ a b hab)
  change (a ≫ x.val.left) ≫ s.proj = (b ≫ x.val.left) ≫ s.proj at h
  simpa only [Category.assoc] using h

private def fpqcSectionDescLeft {U : Over B} (x : sectionSubgroup (D := D) U) :
    U.left ⟶ s.obj.left :=
  EffectiveEpi.desc (pullback.fst U.hom p) (x.val.left ≫ s.proj) (s.fpqcInvariant_section x)

@[reassoc] private theorem fpqcSectionDescLeft_fac {U : Over B}
    (x : sectionSubgroup (D := D) U) :
    pullback.fst U.hom p ≫ s.fpqcSectionDescLeft x = x.val.left ≫ s.proj :=
  EffectiveEpi.fac _ _ (s.fpqcInvariant_section x)

/-- Descend a section on the cover that respects transport by the supplied Čech datum. -/
def fpqcSectionDesc {U : Over B} (x : sectionSubgroup (D := D) U) : U ⟶ s.obj :=
  Over.homMk (s.fpqcSectionDescLeft x) (by
    apply (cancel_epi (pullback.fst U.hom p)).mp
    rw [← Category.assoc, s.fpqcSectionDescLeft_fac, Category.assoc, ← s.square.w,
      ← Category.assoc, Over.w x.val]
    exact pullback.condition.symm)

@[simp] theorem localSection_fpqcSectionDesc {U : Over B} (x : sectionSubgroup (D := D) U) :
    s.localSection (s.fpqcSectionDesc x) = x.val := by
  apply Over.OverMorphism.ext
  apply s.square.hom_ext
  · exact (Over.w _).trans (Over.w _).symm
  · rw [s.localSection_proj]
    exact s.fpqcSectionDescLeft_fac x

/-- Local sections compatible with the datum are represented by the quotient scheme. -/
def fpqcSectionEquiv (U : Over B) : (U ⟶ s.obj) ≃ sectionSubgroup (D := D) U where
  toFun f := ⟨s.localSection f, s.localSection_mem f⟩
  invFun := s.fpqcSectionDesc
  left_inv _ := s.fpqcLocalSection_injective U (s.localSection_fpqcSectionDesc _)
  right_inv x := Subtype.ext (s.localSection_fpqcSectionDesc x)

end Langlands.GroupScheme.Descent.SchemeSolution
