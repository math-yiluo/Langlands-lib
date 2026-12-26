import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.Sections

/-! # Transport of sections over a base -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 65000

universe u
open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard

private lemma mapTransport_bijective {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.Full] [F.Faithful] {X Y : C} {Z W : D}
    (i : Z ≅ F.obj X) (j : F.obj Y ≅ W) (f : (X ⟶ Y) → (Z ⟶ W))
    (h : ∀ w, f w = i.hom ≫ F.map w ≫ j.hom) :
    Function.Bijective f := by
  rw [funext h]
  exact (Iso.homCongr i.symm j).bijective.comp
    ((Functor.FullyFaithful.ofFullyFaithful F).map_bijective X Y)

private lemma mapTransport_add {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive]
    {X Y : C} {Z W : D} (i : Z ⟶ F.obj X) (j : F.obj Y ⟶ W)
    (f : (X ⟶ Y) → (Z ⟶ W)) (h : ∀ w, f w = i ≫ F.map w ≫ j) (v w : X ⟶ Y) :
    f (v + w) = f v + f w := by
  rw [h, h, h, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]

section
variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
variable {B : Scheme.{u}}

/-- Pulling sections along a scheme isomorphism over the base is bijective. -/
lemma sectionTransport_bijective {S T : Scheme.{u}} (a : S ⟶ T) [IsIso a]
    {b : T ⟶ B} {c : S ⟶ B} (h : a ≫ b = c)
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology B) Ab.{u+1})
      (condensedRingObj Λ B)) :
    Function.Bijective (upperStarSectionMap Λ a h N) := by
  subst c
  let e : (a)^*⟦Λ⟧.obj ((b)^*⟦Λ⟧.obj N) ≅ (a ≫ b)^*⟦Λ⟧.obj N :=
    (upperStarComp Λ a b).symm.app N
  refine mapTransport_bijective (a)^*⟦Λ⟧ (Functor.Monoidal.εIso (a)^*⟦Λ⟧) e
    (upperStarSectionMap Λ a (b := b) rfl N) ?_
  intro w
  rw [upperStarSectionMap, eqToHom_refl, Category.comp_id]
  rfl

/-- Section pullback is additive even for a noninvertible map. -/
lemma sectionTransport_add {S T : Scheme.{u}} (a : S ⟶ T)
    {b : T ⟶ B} {c : S ⟶ B} (h : a ≫ b = c)
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology B) Ab.{u+1})
      (condensedRingObj Λ B))
    (v w : 𝟙ₘ ⟶ (b)^*⟦Λ⟧.obj N) :
    upperStarSectionMap Λ a h N (v + w) =
      upperStarSectionMap Λ a h N v + upperStarSectionMap Λ a h N w := by
  subst c
  refine mapTransport_add (a)^*⟦Λ⟧ (Functor.Monoidal.εIso (a)^*⟦Λ⟧).hom
    ((upperStarComp Λ a b).inv.app N)
    (upperStarSectionMap Λ a (b := b) rfl N) ?_ v w
  intro x
  rw [upperStarSectionMap, eqToHom_refl, Category.comp_id]

/-- Global sections of the pullback correspond under an isomorphism
of schemes over the base. -/
def sectionTransport {S T : Scheme.{u}} (a : S ⟶ T) [IsIso a]
    {b : T ⟶ B} {c : S ⟶ B} (h : a ≫ b = c)
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology B) Ab.{u+1})
      (condensedRingObj Λ B)) :
    (𝟙ₘ ⟶ (b)^*⟦Λ⟧.obj N) ≃ (𝟙ₘ ⟶ (c)^*⟦Λ⟧.obj N) :=
  Equiv.ofBijective (upperStarSectionMap Λ a h N) (sectionTransport_bijective Λ a h N)

lemma sectionTransport_apply {S T : Scheme.{u}} (a : S ⟶ T) [IsIso a]
    {b : T ⟶ B} {c : S ⟶ B} (h : a ≫ b = c)
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology B) Ab.{u+1})
      (condensedRingObj Λ B)) (w : 𝟙ₘ ⟶ (b)^*⟦Λ⟧.obj N) :
    sectionTransport Λ a h N w = upperStarSectionMap Λ a h N w := rfl

/-- Section pullback commutes with the comparison for a composite base morphism. -/
lemma sectionTransport_base {S T X : Scheme.{u}} (a : S ⟶ T) {b : T ⟶ B} {c : S ⟶ B}
    (h : a ≫ b = c) (f : B ⟶ X) (hf : a ≫ b ≫ f = c ≫ f)
    (N : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u+1}) (condensedRingObj Λ X))
    (w : 𝟙ₘ ⟶ (b ≫ f)^*⟦Λ⟧.obj N) :
    upperStarSectionMap Λ a hf N w ≫ (upperStarComp Λ c f).hom.app N =
      upperStarSectionMap Λ a h ((f)^*⟦Λ⟧.obj N) (w ≫ (upperStarComp Λ b f).hom.app N) := by
  subst c
  have hc := upperStarComp_hom_app_comp_upperStarComp_hom_app Λ a b f N
  rw [upperStarCongr_hom_app_eq_eqToHom] at hc
  rw [← cancel_mono ((upperStarComp Λ a b).hom.app ((f)^*⟦Λ⟧.obj N))]
  rw [upperStarSectionMap, upperStarSectionMap, Functor.map_comp]
  conv_rhs => simp only [eqToHom_refl, Category.comp_id, Category.assoc, Iso.inv_hom_id_app]
  simp only [Category.assoc, hc]
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Iso.inv_hom_id_app_assoc]
  erw [Category.comp_id]

end

end Langlands.Ngo.Nonstandard
