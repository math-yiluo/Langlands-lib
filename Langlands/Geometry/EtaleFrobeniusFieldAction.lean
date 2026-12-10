import Langlands.Geometry.EtaleFrobeniusStalk
import Langlands.Geometry.EtaleAbsoluteFrobeniusNaturality
import Langlands.Geometry.EtaleSectionPullbackCoherence

/-! # The field automorphism acting at a Frobenius-fixed point -/

noncomputable section

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage EtaleAbsoluteFrobenius

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R]
variable {X Y : Scheme.{u}}

local notation "I[" f "]" => inverseImage f R
local notation "Q" => sections Y R

/-- Pull back sections along an endomorphism over the given point and
identify the coefficients using the commuting triangle. -/
def pointSectionsPullback (S : ℕᵒᵖ ⥤ ModuleSheaf X R)
    (x : Y ⟶ X) (g : Y ⟶ Y) (hg : g ≫ x = x) :
    (S ⋙ I[x]) ⋙ Q ⟶ (S ⋙ I[x]) ⋙ Q :=
  whiskerLeft (S ⋙ I[x]) (sectionsPullback g R) ≫
    (Functor.associator _ _ _).inv ≫
    whiskerRight (whiskerLeft S (projectionInverseImageIso R x x g hg).hom) Q

private theorem pointSectionsPullback_app (S : ℕᵒᵖ ⥤ ModuleSheaf X R)
    (x : Y ⟶ X) (g : Y ⟶ Y) (hg : g ≫ x = x) (m : ℕᵒᵖ) :
    (pointSectionsPullback S x g hg).app m =
      sectionsPullbackWithCoefficients g R
        ((projectionInverseImageIso R x x g hg).hom.app (S.obj m)) := by
  simp only [pointSectionsPullback, sectionsPullbackWithCoefficients, NatTrans.comp_app,
    whiskerLeft_app, whiskerRight_app, associator_inv_app, Category.id_comp, Functor.comp_obj]

private theorem sectionsPullback_congr {f g : Y ⟶ Y} (h : f = g)
    (G : ModuleSheaf Y R) :
    (sectionsPullback f R).app G ≫ (sections Y R).map ((inverseImageCongr R h).hom.app G) =
      (sectionsPullback g R).app G := by
  subst g
  simp

private theorem pointSectionsPullback_comp_eq_id (x : Y ⟶ X) (f g : Y ⟶ Y)
    (hf : f ≫ x = x) (hg : g ≫ x = x) (hfg : g ≫ f = 𝟙 Y) (G : ModuleSheaf X R) :
    sectionsPullbackWithCoefficients f R ((projectionInverseImageIso R x x f hf).hom.app G) ≫
      sectionsPullbackWithCoefficients g R ((projectionInverseImageIso R x x g hg).hom.app G) =
        𝟙 _ := by
  let H := I[x].obj G
  let α := (projectionInverseImageIso R x x f hf).hom.app G
  let β := (projectionInverseImageIso R x x g hg).hom.app G
  let sec := Q
  have hn := (sectionsPullback g R).naturality α
  change sec.map α ≫ (sectionsPullback g R).app H =
    (sectionsPullback g R).app (I[f].obj H) ≫ sec.map (I[g].map α) at hn
  change ((sectionsPullback f R).app H ≫ sec.map α) ≫
    (sectionsPullback g R).app H ≫ sec.map β = 𝟙 _
  rw [Category.assoc, reassoc_of% hn, ← sec.map_comp]
  have hc := projectionInverseImageIso_comp R x x x f g (𝟙 Y) hf hg
    (Category.id_comp x) hfg G
  rw [show I[g].map α ≫ β = _ from hc, sec.map_comp, sec.map_comp,
    ← Category.assoc (sec.map ((inverseImageComp R f g).hom.app H)),
    Category.assoc, sectionsPullback_comp_assoc, reassoc_of% (sectionsPullback_congr hfg H),
    projectionInverseImageIso_id R x (𝟙 Y) (Category.id_comp x) rfl]
  simp only [inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  exact sectionsPullback_id R H

variable {Ω : Type u} [Field Ω]

local notation "Z" => Spec (CommRingCat.of Ω)

/-- At a point fixed by the `n`-th iterate of absolute Frobenius, the
canonical Frobenius structure acts by pullback along a supplied inverse
of the same iterate on the point source, over the point. -/
theorem pointFrobeniusOperator_eq_inverseFrobenius (S : ℕᵒᵖ ⥤ ModuleSheaf X R)
    {p : ℕ} (hp : p.Prime) (hX : (p : Γ(X, ⊤)) = 0) (hZ : (p : Γ(Z, ⊤)) = 0)
    (n : ℕ) (x : Z ⟶ X) (hx : x = x ≫ X.iterateFrobenius hp hX n)
    (g : Z ⟶ Z) (hg : g ≫ x = x) (hbg : (Z).iterateFrobenius hp hZ n ≫ g = 𝟙 Z) :
    pointFrobeniusOperator
        (whiskerLeft S (inverseImageFrobeniusIso hp hX n R).hom ≫ S.rightUnitor.hom) x hx =
      pointSectionsPullback S x g hg := by
  let a := X.iterateFrobenius hp hX n
  let b := (Z).iterateFrobenius hp hZ n
  let hb : b ≫ x = x ≫ a := (Scheme.comp_iterateFrobenius hp x hX hZ n).symm
  let hbx : b ≫ x = x := hb.trans hx.symm
  refine NatTrans.ext (funext fun m => ?_)
  let G := S.obj m
  let E := I[x].obj G
  let sec := sections Z R
  let θ := (projectionInverseImageIso R x x b hbx).hom.app G
  let t : E ⟶ E := (inverseImageCongr R hx).hom.app G ≫ (inverseImageComp R a x).inv.app G ≫
    I[x].map ((inverseImageFrobeniusIso hp hX n R).hom.app G)
  let B := sectionsPullbackWithCoefficients b R θ
  let U := sectionsPullbackWithCoefficients g R ((projectionInverseImageIso R x x g hg).hom.app G)
  have ht : θ ≫ t = (inverseImageFrobeniusIso hp hZ n R).hom.app E := by
    have hn := inverseImageFrobeniusIso_naturality hp hX hZ n x R G
    change (inverseImageSquare R x a b x hb).hom.app G ≫
      I[x].map ((inverseImageFrobeniusIso hp hX n R).hom.app G) = _ at hn
    rw [← hn]
    simp only [θ, t, inverseImageSquare, projectionInverseImageIso, Iso.trans_hom,
      Iso.symm_hom, NatTrans.comp_app, Category.assoc]
    rw [reassoc_of% (inverseImageCongr_trans_app R hbx hx G)]
  have hB : B ≫ sec.map t = 𝟙 _ := by
    change ((sectionsPullback b R).app E ≫ sec.map θ) ≫ sec.map t = 𝟙 _
    rw [Category.assoc, ← sec.map_comp, ht]
    exact sectionsPullbackWithCoefficients_frobenius hp hZ n R E
  have hU : U ≫ B = 𝟙 _ := pointSectionsPullback_comp_eq_id x g b hg hbx hbg G
  rw [pointSectionsPullback_app]
  calc
    _ = sec.map t := by
      simp only [pointFrobeniusOperator, whiskerLeft_app, whiskerRight_app, NatTrans.comp_app,
        Iso.trans_hom, Iso.symm_hom, rightUnitor_hom_app, Functor.comp_obj, Functor.id_obj,
        Category.comp_id, t, Category.assoc, sec, a, G]
    _ = (U ≫ B) ≫ sec.map t := by rw [hU, Category.id_comp]
    _ = U := by rw [Category.assoc, hB, Category.comp_id]

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
