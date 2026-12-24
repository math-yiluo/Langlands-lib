import Langlands.Ngo.Nonstandard.SectionRestriction
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.WeaklyEtaleBaseChange

/-! # Sections of a pulled back module over a fixed base -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.Scheme
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Ngo.Nonstandard
open Geometry.Perverse
attribute [-instance] ModuleRingedComparison.internalPullMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {S T B : Scheme.{u}}
local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The global sections comparison on pulling a module back to a scheme over the base. -/
def sectionOverΓ (t : T ⟶ B) (N : Modules ℓ B) :
    (Sheaf.Γ _ Ab.{u+1}).obj ((t)^*[Ab.{u+1}].obj N.X) ⟶
      (Sheaf.Γ _ Ab.{u+1}).obj ((t)^*⟦Λ⟧.obj N).X :=
  (Sheaf.Γ _ Ab.{u+1}).map ((CondensedRing.upperStarForgetIso Λ t).hom.app N)

private lemma move_iso {C : Type*} [Category* C] {A B D E F : C}
    (i : A ≅ B) (j : E ≅ F) (x : B ⟶ D) (y : D ⟶ F) (z : A ⟶ E)
    (h : i.hom ≫ x ≫ y = z ≫ j.hom) :
    i.inv ≫ z = x ≫ y ≫ j.inv := by
  rw [← cancel_mono j.hom, Category.assoc, ← h, Iso.inv_hom_id_assoc,
    Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma comp_forget (a : S ⟶ T) (t : T ⟶ B) (N : Modules ℓ B) :
    (upperStarComp Ab.{u+1} a t).inv.app N.X ≫
      (CondensedRing.upperStarForgetIso Λ (a ≫ t)).hom.app N =
    (a)^*[Ab.{u+1}].map ((CondensedRing.upperStarForgetIso Λ t).hom.app N) ≫
      (CondensedRing.upperStarForgetIso Λ a).hom.app ((t)^*⟦Λ⟧.obj N) ≫
        ((CondensedRing.upperStarComp Λ a t).inv.app N).hom := by
  let F : Modules ℓ S ⥤ Sheaf (ProEt.topology S) Ab.{u+1} := Mod.forget (coeff ℓ S)
  let i := CondensedRing.upperStarComp Λ a t
  exact move_iso ((upperStarComp Ab.{u+1} a t).app N.X) (F.mapIso (i.app N))
    ((a)^*[Ab.{u+1}].map ((CondensedRing.upperStarForgetIso Λ t).hom.app N))
    ((CondensedRing.upperStarForgetIso Λ a).hom.app ((t)^*⟦Λ⟧.obj N))
    ((CondensedRing.upperStarForgetIso Λ (a ≫ t)).hom.app N)
    (CondensedRing.upperStarComp_hom_app_upperStarForgetIso Λ a t N)

private lemma sectionOverΓ_comp (a : S ⟶ T) (t : T ⟶ B) (N : Modules ℓ B) :
    (resOver Ab.{u+1} a (rfl : a ≫ t = a ≫ t)).app N.X ≫ sectionOverΓ (a ≫ t) N =
    sectionOverΓ t N ≫ (globalSectionsToUpperStar Ab.{u+1} a).app ((t)^*⟦Λ⟧.obj N).X ≫
      sectionOverΓ a ((t)^*⟦Λ⟧.obj N) ≫
        (Sheaf.Γ _ Ab.{u+1}).map ((CondensedRing.upperStarComp Λ a t).inv.app N).hom := by
  unfold sectionOverΓ
  rw [resOver_app, upperStarFactor_rfl, Category.assoc, ← Functor.map_comp, comp_forget,
    Functor.map_comp, Functor.map_comp]
  exact (NatTrans.naturality_assoc (globalSectionsToUpperStar Ab.{u+1} a)
    ((CondensedRing.upperStarForgetIso Λ t).hom.app N) _).symm

/-- Restriction over the base agrees with pullback of module sections. -/
lemma sectionOverΓ_resOver (a : S ⟶ T) {t : T ⟶ B} {s : S ⟶ B} (h : a ≫ t = s)
    (N : Modules ℓ B) (w : 𝟙_ (Modules ℓ T) ⟶ (t)^*⟦Λ⟧.obj N)
    (z : (Sheaf.Γ _ Ab.{u+1}).obj ((t)^*[Ab.{u+1}].obj N.X))
    (hz : sectionOverΓ t N z = sectionΓ ℓ w) :
    sectionOverΓ s N ((resOver Ab.{u+1} a h).app N.X z) =
      sectionΓ ℓ (CondensedRing.upperStarSectionMap Λ a h N w) := by
  subst s
  refine (ConcreteCategory.comp_apply ((resOver Ab.{u+1} a (rfl : a ≫ t = a ≫ t)).app N.X)
    (sectionOverΓ (a ≫ t) N) z).symm.trans ?_
  erw [sectionOverΓ_comp, ConcreteCategory.comp_apply, hz,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  unfold sectionOverΓ
  erw [sectionΓ_pull, sectionΓ_comp, CondensedRing.upperStarSectionMap, eqToHom_refl,
    Category.comp_id, Category.assoc]

/-- Precomposing a lift restricts the germ as an abelian section. -/
lemma germ_resOver (P : Sheaf (ProEt.topology B) Ab.{u+1}) (V : B.ProEt)
    {t : T ⟶ B} {s : S ⟶ B} (b : T ⟶ V.left) (hb : b ≫ V.hom = t)
    (a : S ⟶ T) (ha : a ≫ t = s) (hab : (a ≫ b) ≫ V.hom = s) :
    germ Ab.{u+1} t P (overLift V b hb) ≫ (resOver Ab.{u+1} a ha).app P =
      germ Ab.{u+1} s P (overLift V (a ≫ b) hab) := by
  simp only [germ_overLift, Category.assoc, resOver_comp _ a b ha hb hab P]

end Langlands.Ngo.Nonstandard
