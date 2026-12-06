import Langlands.Geometry.EtaleInverseImageSquareLaws
import Langlands.Shimura.PEL.HarrisKottwitzSpecialization

/-!
# Naturality of smooth proper specialization with coefficients

The geometric generic and special pullbacks induced by a morphism of models
commute with specialization. The fibre coefficient maps are induced from the
model coefficient morphism by geometric inverse image.
-/

noncomputable section

universe u wX wY wXt wYt wXη wXs wYη wYs wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
  EtaleCoefficientUniverseLift

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisKottwitz

section Fibre

variable {X Y Xt Yt : Scheme.{u}} {R : Type u} [CommRing R]
  {f : Y ⟶ X} {ft : Yt ⟶ Xt} {i : Xt ⟶ X} {j : Yt ⟶ Y} (e : j ≫ f = ft ≫ i)
  {F : ModuleSheaf X R} {G : ModuleSheaf Y R} {Ft : ModuleSheaf Xt R} {Gt : ModuleSheaf Yt R}
  (a : (inverseImage f R).obj F ⟶ G)
  (b : (inverseImage i R).obj F ≅ Ft) (c : (inverseImage j R).obj G ≅ Gt)

/-- The coefficient map on a fibre obtained from a coefficient map on the models. -/
def geometricFibreCoefficientMap : (inverseImage ft R).obj Ft ⟶ Gt :=
  (inverseImage ft R).map b.inv ≫
    (inverseImageSquare R f i j ft e).inv.app F ≫ (inverseImage j R).map a ≫ c.hom

variable [HasDerivedCategory.{wX} (ModuleSheaf X R)] [HasDerivedCategory.{wY} (ModuleSheaf Y R)]
  [HasDerivedCategory.{wXt} (ModuleSheaf Xt R)] [HasDerivedCategory.{wYt} (ModuleSheaf Yt R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- Restricting cohomology to fibres commutes with the pullback defined by the induced
coefficient map. -/
@[reassoc]
theorem cohomologyPullbackWithCoefficients_geometricFibre (n : ℕ) :
    cohomologyPullbackWithCoefficients i R n b.hom ≫
        cohomologyPullbackWithCoefficients ft R n (geometricFibreCoefficientMap e a b c) =
      cohomologyPullbackWithCoefficients f R n a ≫
        cohomologyPullbackWithCoefficients j R n c.hom := by
  refine cohomologyPullbackWithCoefficients_square e.symm a _ b.hom c.hom ?_ n
  have he {g g' : Yt ⟶ X} (h : g = g') :
      (inverseImageCongr R h.symm).inv = (inverseImageCongr R h).hom := by
    subst g'
    simp only [inverseImageCongr_refl, Iso.refl_inv, Iso.refl_hom]
  simp only [geometricFibreCoefficientMap, inverseImageSquare, projectionInverseImageIso,
    Iso.symm_inv, Iso.trans_inv, NatTrans.comp_app, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id_app_assoc, he e, Iso.hom_inv_id_app_assoc]

end Fibre

section Specialization

variable {A : Type u} [CommRing A] [IsStrictlyHenselianLocalRing A]
  {Ωη Ωs : Type u} [Field Ωη] [Field Ωs] [IsSepClosed Ωη] [IsSepClosed Ωs]
  {tη : Spec (.of Ωη) ⟶ Spec (.of A)} {ts : Spec (.of Ωs) ⟶ Spec (.of A)}
  {X Y Xη Yη Xs Ys : Scheme.{u}} {π : X ⟶ Spec (.of A)} {ρ : Y ⟶ Spec (.of A)}
  [Smooth π] [IsProper π] [Smooth ρ] [IsProper ρ]
  {πη : Xη ⟶ Spec (.of Ωη)} {πs : Xs ⟶ Spec (.of Ωs)}
  {ρη : Yη ⟶ Spec (.of Ωη)} {ρs : Ys ⟶ Spec (.of Ωs)}
  {iη : Xη ⟶ X} {is : Xs ⟶ X} {jη : Yη ⟶ Y} {js : Ys ⟶ Y}
  (sqXη : IsPullback πη iη tη π) (sqXs : IsPullback πs is ts π)
  (sqYη : IsPullback ρη jη tη ρ) (sqYs : IsPullback ρs js ts ρ)
  {R : Type u} [CommRing R] {F : ModuleSheaf X R} {G : ModuleSheaf Y R}
  {Fη : ModuleSheaf Xη R} {Fs : ModuleSheaf Xs R}
  {Gη : ModuleSheaf Yη R} {Gs : ModuleSheaf Ys R}
  [HasDerivedCategory.{wX} (ModuleSheaf X R)] [HasDerivedCategory.{wY} (ModuleSheaf Y R)]
  [HasDerivedCategory.{wXη} (ModuleSheaf Xη R)] [HasDerivedCategory.{wXs} (ModuleSheaf Xs R)]
  [HasDerivedCategory.{wYη} (ModuleSheaf Yη R)] [HasDerivedCategory.{wYs} (ModuleSheaf Ys R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
  {N : ℕ} (hN₀ : N ≠ 0) (hNA : IsUnit (N : Γ(Spec (.of A), ⊤)))
  (hF : N • 𝟙 F = 0) (hFLC : Scheme.IsSetFLC ((sheafLift R X).obj F))
  (hG : N • 𝟙 G = 0) (hGLC : Scheme.IsSetFLC ((sheafLift R Y).obj G))
  (bη : (inverseImage iη R).obj F ≅ Fη) (bs : (inverseImage is R).obj F ≅ Fs)
  (cη : (inverseImage jη R).obj G ≅ Gη) (cs : (inverseImage js R).obj G ≅ Gs)
  {f : Y ⟶ X} {fη : Yη ⟶ Xη} {fs : Ys ⟶ Xs}
  (eη : jη ≫ f = fη ≫ iη) (es : js ≫ f = fs ≫ is) (a : (inverseImage f R).obj F ⟶ G)

/-- Pullbacks on the geometric fibres of smooth proper models commute with
specialization, with the coefficient morphism induced from the models at each fibre. -/
@[reassoc]
theorem geometricSpecializationIso_naturality (n : ℕ) :
    cohomologyPullbackWithCoefficients fη R n (geometricFibreCoefficientMap eη a bη cη) ≫
        (geometricSpecializationIso sqYη sqYs hN₀ hNA hG hGLC cη cs n).hom =
      (geometricSpecializationIso sqXη sqXs hN₀ hNA hF hFLC bη bs n).hom ≫
        cohomologyPullbackWithCoefficients fs R n (geometricFibreCoefficientMap es a bs cs) := by
  apply (cancel_epi (geometricFibreCohomologyIso sqXη hN₀ hNA hF hFLC bη n).hom).mp
  simp only [geometricFibreCohomologyIso_hom,
    cohomologyPullbackWithCoefficients_geometricFibre_assoc,
    cohomologyPullback_comp_geometricSpecializationIso_assoc,
    cohomologyPullback_comp_geometricSpecializationIso]
  exact (cohomologyPullbackWithCoefficients_geometricFibre es a bs cs n).symm

end Specialization

end Langlands.Shimura.PEL.HarrisKottwitz
