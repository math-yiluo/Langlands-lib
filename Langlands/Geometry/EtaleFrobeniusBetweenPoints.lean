import Batteries.Tactic.OpenPrivate
import Langlands.Geometry.EtaleModelPointSections

/-! # The local Frobenius operator between the two legs of a correspondence -/

noncomputable section

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open private modelPointSectionsIso_hom_app from Langlands.Geometry.EtaleModelPointSections

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage EtaleAbsoluteFrobenius

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000

variable {R : Type u} [CommRing R] {X Z C : Scheme.{u}}

local notation "I[" f "]" => inverseImage f R
local notation "Q" => sections Z R

private theorem sectionsPullbackBetweenPoints_comp_inverse (x y : Z ⟶ X) (g f : Z ⟶ Z)
    (hg : g ≫ x = y) (hf : f ≫ y = x) (hfg : f ≫ g = 𝟙 Z) (G : ModuleSheaf X R) :
    sectionsPullbackWithCoefficients g R ((projectionInverseImageIso R x y g hg).hom.app G) ≫
      sectionsPullbackWithCoefficients f R ((projectionInverseImageIso R y x f hf).hom.app G) =
        𝟙 _ := by
  let H := I[x].obj G
  let α := (projectionInverseImageIso R x y g hg).hom.app G
  let β := (projectionInverseImageIso R y x f hf).hom.app G
  have hn := (sectionsPullback f R).naturality α
  change (Q).map α ≫ (sectionsPullback f R).app (I[y].obj G) =
    (sectionsPullback f R).app (I[g].obj H) ≫ (Q).map (I[f].map α) at hn
  change ((sectionsPullback g R).app H ≫ (Q).map α) ≫
    (sectionsPullback f R).app (I[y].obj G) ≫ (Q).map β = 𝟙 _
  rw [Category.assoc, reassoc_of% hn, ← (Q).map_comp]
  have hc := projectionInverseImageIso_comp R x y x g f (𝟙 Z) hg hf
    (Category.id_comp x) hfg G
  rw [show I[f].map α ≫ β = _ from hc, (Q).map_comp, (Q).map_comp,
    ← Category.assoc ((Q).map ((inverseImageComp R g f).hom.app H)),
    Category.assoc, sectionsPullback_comp_assoc]
  have he {k l : Z ⟶ Z} (e : k = l) :
      (sectionsPullback k R).app H ≫ (Q).map ((inverseImageCongr R e).hom.app H) =
        (sectionsPullback l R).app H := by
    subst l
    simp
  rw [reassoc_of% (he hfg), projectionInverseImageIso_id R x (𝟙 Z) (Category.id_comp x) rfl]
  simp only [inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  exact sectionsPullback_id R H

private theorem sectionsMap_eq_inverseFrobenius
    {p : ℕ} (hp : p.Prime) (hX : (p : Γ(X, ⊤)) = 0) (hZ : (p : Γ(Z, ⊤)) = 0)
    (n : ℕ) (x y : Z ⟶ X) (hx : x = y ≫ X.iterateFrobenius hp hX n)
    (g : Z ⟶ Z) (hg : g ≫ x = y) (hfg : Z.iterateFrobenius hp hZ n ≫ g = 𝟙 Z)
    (G : ModuleSheaf X R) :
    (Q).map ((inverseImageCongr R hx).hom.app G ≫
      (inverseImageComp R (X.iterateFrobenius hp hX n) y).inv.app G ≫
      I[y].map ((inverseImageFrobeniusIso hp hX n R).hom.app G)) =
    sectionsPullbackWithCoefficients g R ((projectionInverseImageIso R x y g hg).hom.app G) := by
  let A := X.iterateFrobenius hp hX n
  let F := Z.iterateFrobenius hp hZ n
  let hF : F ≫ y = y ≫ A := (Scheme.comp_iterateFrobenius hp y hX hZ n).symm
  let hFx : F ≫ y = x := hF.trans hx.symm
  let E := I[y].obj G
  let θ := (projectionInverseImageIso R y x F hFx).hom.app G
  let t := (inverseImageCongr R hx).hom.app G ≫ (inverseImageComp R A y).inv.app G ≫
    I[y].map ((inverseImageFrobeniusIso hp hX n R).hom.app G)
  let B := sectionsPullbackWithCoefficients F R θ
  let U := sectionsPullbackWithCoefficients g R ((projectionInverseImageIso R x y g hg).hom.app G)
  have ht : θ ≫ t = (inverseImageFrobeniusIso hp hZ n R).hom.app E := by
    have hn := inverseImageFrobeniusIso_naturality hp hX hZ n y R G
    change (inverseImageSquare R y A F y hF).hom.app G ≫
      I[y].map ((inverseImageFrobeniusIso hp hX n R).hom.app G) = _ at hn
    rw [← hn]
    simp only [θ, t, inverseImageSquare, projectionInverseImageIso, Iso.trans_hom,
      Iso.symm_hom, NatTrans.comp_app, Category.assoc]
    rw [reassoc_of% (inverseImageCongr_trans_app R hFx hx G)]
  have hB : B ≫ (Q).map t = 𝟙 _ := by
    change ((sectionsPullback F R).app E ≫ (Q).map θ) ≫ (Q).map t = 𝟙 _
    rw [Category.assoc, ← (Q).map_comp, ht]
    exact sectionsPullbackWithCoefficients_frobenius hp hZ n R E
  have hU : U ≫ B = 𝟙 _ :=
    sectionsPullbackBetweenPoints_comp_inverse x y g F hg hFx hfg G
  change (Q).map t = U
  calc
    (Q).map t = (U ≫ B) ≫ (Q).map t := by rw [hU, Category.id_comp]
    _ = U := by rw [Category.assoc, hB, Category.comp_id]

variable {a b : C ⟶ X} {S : ℕᵒᵖ ⥤ ModuleSheaf X R}

/-- Take sections of the pullback of a correspondence coefficient at a point,
using the composite with each leg to express its source and target. -/
def correspondencePointSectionsMap (v : S ⋙ I[b] ⟶ S ⋙ I[a]) (z : Z ⟶ C) :
    (S ⋙ I[z ≫ b]) ⋙ Q ⟶ (S ⋙ I[z ≫ a]) ⋙ Q :=
  (modelPointSectionsIso S b z rfl).inv ≫ whiskerRight (whiskerRight v I[z]) Q ≫
    (modelPointSectionsIso S a z rfl).hom

private theorem modelPointSectionsIso_inv_app_comp (L : ℕᵒᵖ ⥤ ModuleSheaf X R)
    (b : C ⟶ X) (z : Z ⟶ C) (i : ℕᵒᵖ) :
    (modelPointSectionsIso L b z rfl).inv.app i =
      (Q).map ((inverseImageComp R b z).inv.app (L.obj i)) := by
  apply (cancel_mono ((modelPointSectionsIso L b z rfl).hom.app i)).mp
  rw [Iso.inv_hom_id_app, modelPointSectionsIso_hom_app, ← (Q).map_comp]
  simp [projectionInverseImageIso]

/-- At an agreement point of a correspondence twisted by absolute Frobenius,
the local operator first pulls sections back along inverse Frobenius on the
point field and then applies the correspondence coefficient map. -/
theorem localOperator_iterateFrobenius_eq_inversePullback_app
    {Ω : Type u} [Field Ω] {p : ℕ} (hp : p.Prime)
    (hX : (p : Γ(X, ⊤)) = 0) (hZ : (p : Γ(Spec (.of Ω), ⊤)) = 0)
    (n : ℕ) (v : S ⋙ I[b] ⟶ S ⋙ I[a]) (z : Spec (.of Ω) ⟶ C)
    (h : z ≫ a = (z ≫ b) ≫ X.iterateFrobenius hp hX n)
    (g : Spec (.of Ω) ⟶ Spec (.of Ω)) (hg : g ≫ (z ≫ a) = z ≫ b)
    (hfg : (Spec (.of Ω)).iterateFrobenius hp hZ n ≫ g = 𝟙 _) (i : ℕᵒᵖ) :
    (localOperator
        (whiskerLeft S (inverseImageFrobeniusIso hp hX n R).hom ≫ S.rightUnitor.hom)
        v z h).app i ≫ (modelPointSectionsIso S a z rfl).hom.app i =
      (modelPointSectionsIso S a z rfl).hom.app i ≫
        sectionsPullbackWithCoefficients g R
          ((projectionInverseImageIso R (z ≫ a) (z ≫ b) g hg).hom.app (S.obj i)) ≫
        (correspondencePointSectionsMap v z).app i := by
  let A := X.iterateFrobenius hp hX n
  let G := S.obj i
  have hs : (inverseImageSquare R a A z (z ≫ b) h).hom.app G =
      (projectionInverseImageIso R a (z ≫ a) z rfl).hom.app G ≫
        (inverseImageCongr R h).hom.app G ≫ (inverseImageComp R A (z ≫ b)).inv.app G := by
    simp only [inverseImageSquare, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    rw [reassoc_of% (projectionInverseImageIso_congr_comp R a z rfl h G)]
  have hf := sectionsMap_eq_inverseFrobenius hp hX hZ n (z ≫ a) (z ≫ b) h g hg hfg G
  simp only [localOperator, correspondencePointSectionsMap, modelPointSectionsIso_hom_app,
    modelPointSectionsIso_inv_app_comp, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    rightUnitor_hom_app, Functor.comp_obj]
  rw [← hf, hs]
  simp only [A, G, Functor.map_comp, Category.assoc]
  have hi := (I[z ≫ b] ⋙ sections (Spec (.of Ω)) R).map_id (S.obj i)
  dsimp only [Functor.comp_obj, Functor.comp_map] at hi
  rw [hi]
  erw [Category.id_comp]

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
