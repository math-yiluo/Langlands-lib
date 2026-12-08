import Langlands.Cohomology.HarrisCMCohomology.GaloisSmoothFiniteLevel
import Langlands.Geometry.EtaleAbsoluteFrobeniusNaturality
import Langlands.Geometry.EtaleCoefficientDiagramPullback

/-! # Frobenius with coefficients pulled back from a base scheme -/

noncomputable section

namespace Langlands.Geometry.EtaleAbsoluteFrobenius

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Functor
  _root_.CategoryTheory.Limits
open EtaleDerivedSections EtaleInverseImage EtaleDerivedGlobalPullback
open Langlands.Cohomology.EtaleBaseChangeFiniteLevel

universe u wY wR

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {R : Type u} [CommRing R]

local notation "I[" m "]" => inverseImage m R

private theorem inverseImageSquare_over
    (a : X ⟶ X) (b g : Y ⟶ Y) (hb : b ≫ f = f ≫ a) (hg : g ≫ f = f)
    (h : (g ≫ b) ≫ f = f ≫ a) (G : ModuleSheaf X R) :
    I[g].map ((inverseImageSquare R f a b f hb).hom.app G) ≫
        (projectionInverseImageIso R f f g hg).hom.app (I[a].obj G) =
      (inverseImageComp R b g).hom.app (I[f].obj G) ≫
        (inverseImageSquare R f a (g ≫ b) f h).hom.app G := by
  have hg' : g ≫ f ≫ a = f ≫ a := by rw [← Category.assoc, hg]
  have h₁ := projectionInverseImageIso_paste R f (f ≫ a) (f ≫ a) b g (g ≫ b) hb hg' h rfl G
  have h₂ : I[g].map ((inverseImageComp R a f).hom.app G) ≫
        (projectionInverseImageIso R (f ≫ a) (f ≫ a) g hg').hom.app G =
      (projectionInverseImageIso R f f g hg).hom.app (I[a].obj G) ≫
        (inverseImageComp R a f).hom.app G := by
    simpa only [projectionInverseImageIso, Iso.trans_hom, NatTrans.comp_app,
      inverseImageCongr_refl, Iso.refl_hom, Category.comp_id] using
      projectionInverseImageIso_paste R a (f ≫ a) (f ≫ a) f g f rfl hg' rfl hg G
  let e := (inverseImageComp R a f).app G
  apply (Iso.cancel_iso_hom_right _ _ e).mp
  change _ ≫ (inverseImageComp R a f).hom.app G = _ ≫ (inverseImageComp R a f).hom.app G
  rw [Category.assoc, ← h₂, ← I[g].map_comp_assoc]
  simp only [inverseImageSquare, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.inv_hom_id_app, Category.comp_id]
  simpa only [projectionInverseImageIso, Iso.trans_hom, NatTrans.comp_app, inverseImageCongr_refl,
    Iso.refl_hom, NatTrans.id_app, Category.comp_id] using h₁

variable {p : ℕ} (hp : p.Prime) (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ)
variable (F : Y ⟶ Y)

local notation "a" => X.iterateFrobenius hp hX n

/-- The Frobenius coefficient map obtained from a sheaf on the base, using
the absolute Frobenius identification there. -/
def frobeniusFromBaseCoefficient (hF : F ≫ f = f ≫ a) :
    I[f] ⋙ I[F] ⟶ I[f] :=
  (inverseImageSquare R f a F f hF).hom ≫
    whiskerRight (inverseImageFrobeniusIso hp hX n R).hom I[f] ≫ I[f].leftUnitor.hom

@[simp]
theorem frobeniusFromBaseCoefficient_app (hF : F ≫ f = f ≫ a) (G : ModuleSheaf X R) :
    (frobeniusFromBaseCoefficient f hp hX n F hF).app G =
      (inverseImageSquare R f a F f hF).hom.app G ≫
        I[f].map ((inverseImageFrobeniusIso hp hX n R).hom.app G) := by
  simp only [frobeniusFromBaseCoefficient, NatTrans.comp_app, whiskerRight_app,
    leftUnitor_hom_app]
  congr 1

variable [HasDerivedCategory.{wY} (ModuleSheaf Y R)] [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- If the geometric Frobenius lift factors as a map over the base followed
by absolute Frobenius, its action on cohomology with the descended
coefficients is the pullback along the map over the base. -/
theorem cohomologyPullbackWithCoefficients_frobeniusFromBase
    (hY : (p : Γ(Y, ⊤)) = 0) (g : Y ⟶ Y) (hg : g ≫ f = f)
    (hF : F ≫ f = f ≫ a) (hcomp : g ≫ Y.iterateFrobenius hp hY n = F)
    (G : ModuleSheaf X R) (q : ℕ) :
    cohomologyPullbackWithCoefficients F R q ((frobeniusFromBaseCoefficient f hp hX n F hF).app G) =
      cohomologyPullbackWithCoefficients g R q ((projectionInverseImageIso R f f g hg).hom.app G) := by
  let b := Y.iterateFrobenius hp hY n
  let hb : b ≫ f = f ≫ a := (Scheme.comp_iterateFrobenius hp f hX hY n).symm
  let E := I[f].obj G
  let α := (inverseImageFrobeniusIso hp hY n R).hom.app E
  let β := (projectionInverseImageIso R f f g hg).hom.app G
  subst F
  have h := cohomologyPullbackWithCoefficients_comp R b g q α β
  rw [show cohomologyPullbackWithCoefficients b R q α = 𝟙 _ from
    cohomologyPullbackWithCoefficients_frobenius hp hY n R q E, Category.id_comp] at h
  rw [frobeniusFromBaseCoefficient_app]
  rw [h]
  congr 1
  have hα : α = (inverseImageSquare R f a b f hb).hom.app G ≫
      I[f].map ((inverseImageFrobeniusIso hp hX n R).hom.app G) :=
    (inverseImageFrobeniusIso_naturality hp hX hY n f R G).symm
  have hβ := (projectionInverseImageIso R f f g hg).hom.naturality
    ((inverseImageFrobeniusIso hp hX n R).hom.app G)
  change I[g].map (I[f].map ((inverseImageFrobeniusIso hp hX n R).hom.app G)) ≫ β = _ at hβ
  rw [hα, I[g].map_comp, Category.assoc, hβ, ← Category.assoc (I[g].map _),
    inverseImageSquare_over f a b g hb hg hF]
  simp only [E, Category.assoc, Iso.inv_hom_id_app_assoc]
  rfl

end Langlands.Geometry.EtaleAbsoluteFrobenius
