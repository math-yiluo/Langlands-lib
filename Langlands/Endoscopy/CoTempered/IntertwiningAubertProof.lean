import Langlands.Endoscopy.CoTempered.RegularSpecializationProof

/-! # Aubert duality of intertwining operators

This file proves `IntertwiningAubertStatement` (Proposition B.3.2 of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin), together with elementary facts on maps of full subcategories
of smooth representations and on transported images under a functor.
-/

namespace Langlands.Endoscopy.CoTempered
open CategoryTheory

universe u v

section Morphisms
variable {H : Type u} [Group H] [TopologicalSpace H] {Q : ObjectProperty (SmoothRep.{0, u, v} ℂ H)}
  {X Y Z : Q.FullSubcategory}

/-- Maps of a full subcategory of smooth representations agree once their underlying
linear maps agree. -/
theorem smoothHom_ext {f g : X ⟶ Y}
    (h : (SmoothRep.hom f.hom).toLinearMap = (SmoothRep.hom g.hom).toLinearMap) : f = g := by
  apply ObjectProperty.hom_ext
  rw [← SmoothRep.ofHom_hom f.hom, ← SmoothRep.ofHom_hom g.hom]
  congr 1
  exact Representation.IntertwiningMap.ext h

theorem smoothHom_zero :
    (SmoothRep.hom (0 : X ⟶ Y).hom).toLinearMap = 0 := rfl

theorem smoothHom_smul (c : ℂ) (f : X ⟶ Y) :
    (SmoothRep.hom (c • f).hom).toLinearMap = c • (SmoothRep.hom f.hom).toLinearMap := rfl

theorem smoothHom_id :
    (SmoothRep.hom (𝟙 X : X ⟶ X).hom).toLinearMap = LinearMap.id := rfl

theorem smoothHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    (SmoothRep.hom (f ≫ g).hom).toLinearMap =
      (SmoothRep.hom g.hom).toLinearMap ∘ₗ (SmoothRep.hom f.hom).toLinearMap := rfl

end Morphisms

section Dual

/-- Transported images of composites are composites of transported images. -/
theorem dualMap_comp {C : Type*} [Category C] (D : C ⥤ C) {X Y Z X' Y' Z' : C}
    (ιX : D.obj X ≅ X') (ιY : D.obj Y ≅ Y') (ιZ : D.obj Z ≅ Z') (f : X ⟶ Y) (g : Y ⟶ Z) :
    dualMap D ιX ιZ (f ≫ g) = dualMap D ιX ιY f ≫ dualMap D ιY ιZ g := by
  simp [dualMap]

/-- A faithful additive functor sends nonzero maps to nonzero transported maps. -/
theorem dualMap_ne_zero {C : Type*} [Category C] [Preadditive C] (D : C ⥤ C) [D.Additive]
    [D.Faithful] {X Y X' Y' : C} (ι : D.obj X ≅ X') (ι' : D.obj Y ≅ Y') {f : X ⟶ Y}
    (hf : f ≠ 0) : dualMap D ι ι' f ≠ 0 := by
  intro h
  apply hf
  apply D.map_injective
  have h2 : D.map f = ι.hom ≫ dualMap D ι ι' f ≫ ι'.inv := by simp [dualMap]
  rw [h2, h, D.map_zero]
  simp

end Dual

theorem intertwiningAubert : IntertwiningAubertStatement.{u, v} := by
  intro H _ _ Q D _ _ X Y X' Y' ι ι' T U hdef hT hU
  have hU0 : hdef.second.op 0 ≠ 0 := by
    rw [hdef.second_zero]
    intro h
    apply hU
    exact smoothHom_ext (h.trans smoothHom_zero.symm)
  obtain ⟨c, hc⟩ := regularSpecialization hdef.source hdef.target hdef.first hdef.second
    hdef.countable hdef.generic hU0
  rw [hdef.first_zero, hdef.second_zero] at hc
  have hfc : dualMap D ι ι' T = c • U :=
    smoothHom_ext (by rw [smoothHom_smul]; exact hc)
  refine ⟨c, ?_, hfc⟩
  rintro rfl
  rw [zero_smul] at hfc
  exact dualMap_ne_zero D ι ι' hT hfc

end Langlands.Endoscopy.CoTempered
