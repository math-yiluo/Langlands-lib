import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Beauville–Laszlo patching for finite projective modules -/

noncomputable section
universe u

open CategoryTheory TensorProduct

namespace Langlands.CommutativeAlgebra.BeauvilleLaszlo

/-- The affine vector bundle condition, with no choice of rank or basis. -/
def finiteProjective (R : Type u) [CommRing R] : ObjectProperty (ModuleCat.{u} R) :=
  fun M => Module.Finite R M ∧ Module.Projective R M

section Square

variable {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (i : A →+* B) (j : A →+* C) (p : B →+* D) (q : C →+* D)
    (h : p.comp i = q.comp j)

/-- A triple with any comparison map on the intersection. -/
abbrev Comparison := Comma (ModuleCat.extendScalars.{u} p) (ModuleCat.extendScalars.{u} q)

/-- Finite projectives on the two pieces identified on the intersection. -/
def patchingDatum : ObjectProperty (Comparison p q) :=
  fun X => finiteProjective B X.left ∧ finiteProjective C X.right ∧ IsIso X.hom

/-- Both iterated extensions identify with direct extension to the intersection. -/
def overlapIso :
    ModuleCat.extendScalars.{u} i ⋙ ModuleCat.extendScalars p ≅
      ModuleCat.extendScalars j ⋙ ModuleCat.extendScalars q :=
  (ModuleCat.extendScalarsComp i p).symm ≪≫
    eqToIso (congrArg (ModuleCat.extendScalars.{u}) h) ≪≫ ModuleCat.extendScalarsComp j q

/-- Restrict all modules and all linear maps to the two pieces. -/
def compareModules : ModuleCat.{u} A ⥤ Comparison p q where
  obj M := ⟨(ModuleCat.extendScalars i).obj M, (ModuleCat.extendScalars j).obj M,
    (overlapIso i j p q h).hom.app M⟩
  map f := ⟨(ModuleCat.extendScalars i).map f, (ModuleCat.extendScalars j).map f,
    (overlapIso i j p q h).hom.naturality f⟩
  map_id _ := by ext <;> simp
  map_comp _ _ := by ext <;> simp

set_option backward.isDefEq.respectTransparency false in
lemma finiteProjective_extend (M : ModuleCat.{u} A) (hM : finiteProjective A M) :
    finiteProjective B ((ModuleCat.extendScalars i).obj M) := by
  let := i.toAlgebra
  have := hM.1
  have := hM.2
  exact ⟨inferInstanceAs (Module.Finite B (B ⊗[A] M)),
    inferInstanceAs (Module.Projective B (B ⊗[A] M))⟩

/-- Restriction on the full categories of finite projective modules and patching data. -/
def restrictBundles : (finiteProjective A).FullSubcategory ⥤ (patchingDatum p q).FullSubcategory :=
  (patchingDatum p q).lift ((finiteProjective A).ι ⋙ compareModules i j p q h) fun M =>
    ⟨finiteProjective_extend i M.obj M.property, finiteProjective_extend j M.obj M.property,
      inferInstanceAs (IsIso ((overlapIso i j p q h).hom.app M.obj))⟩

end Square

variable {A : Type u} [CommRing A] (f : A)

/-- The ordinary adic completion of the ring. -/
abbrev Completion := AdicCompletion (Ideal.span {f}) A

/-- The punctured completion. -/
abbrev Puncture := Localization.Away (algebraMap A (Completion f) f)

/-- The canonical map from the principal open to the punctured completion on rings. -/
def toPuncture : Localization.Away f →+* Puncture f :=
  IsLocalization.Away.map _ _ (algebraMap A (Completion f)) f

lemma square : (toPuncture f).comp (algebraMap A (Localization.Away f)) =
    (algebraMap (Completion f) (Puncture f)).comp (algebraMap A (Completion f)) := by
  ext a
  simp [toPuncture, IsLocalization.Away.map]

/-- Beauville–Laszlo patching by the actual base change functor. -/
def VectorBundlePatchingStatement : Prop :=
  ∀ (A : Type u) [CommRing A] (f : A), IsRegular f →
    (restrictBundles _ _ _ _ (square f)).IsEquivalence

end Langlands.CommutativeAlgebra.BeauvilleLaszlo
