import Langlands.Cohomology.EtaleSmoothProperInertia.StrictlyLocalPullback
import Langlands.Cohomology.HarrisCMCohomology.GaloisSmoothFiniteLevel

/-!
# Smooth proper cohomology comparison for the Harris Lefschetz calculation
-/

noncomputable section

universe u wX wY wXt wYt wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
  EtaleCoefficientUniverseLift
open Langlands.Cohomology.EtaleSmoothProperInertia
open Langlands.Cohomology.EtaleBaseChangeFiniteLevel

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisKottwitz

section Fibre

variable {A : Type u} [CommRing A] [IsStrictlyHenselianLocalRing A]
  {Ω : Type u} [Field Ω] [IsSepClosed Ω] {t : Spec (.of Ω) ⟶ Spec (.of A)}
  {X Xt : Scheme.{u}} {π : X ⟶ Spec (.of A)} [Smooth π] [IsProper π]
  {πt : Xt ⟶ Spec (.of Ω)} {i : Xt ⟶ X}
  (sq : IsPullback πt i t π)
  {R : Type u} [CommRing R] {F : ModuleSheaf X R} {Ft : ModuleSheaf Xt R}
  [HasDerivedCategory.{wX} (ModuleSheaf X R)] [HasDerivedCategory.{wXt} (ModuleSheaf Xt R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
  {N : ℕ} (hN₀ : N ≠ 0) (hNA : IsUnit (N : Γ(Spec (.of A), ⊤)))
  (hF : N • 𝟙 F = 0) (hFLC : Scheme.IsSetFLC ((sheafLift R X).obj F))
  (ε : (inverseImage i R).obj F ≅ Ft) (q : ℕ)

/-- Pullback to a geometric fibre of a smooth proper scheme over a strictly henselian
local base, followed by the chosen identification of the fibre coefficients. -/
def geometricFibreCohomologyIso : (cohomology X R q).obj F ≅ (cohomology Xt R q).obj Ft := by
  letI : IsIso ((cohomologyPullback i R q).app F) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_cohomologyPullback_app_of_smooth_of_isProper A π sq N hN₀ hNA R F hF hFLC q)
  exact asIso ((cohomologyPullback i R q).app F) ≪≫ (cohomology Xt R q).mapIso ε

@[simp]
theorem geometricFibreCohomologyIso_hom :
    (geometricFibreCohomologyIso sq hN₀ hNA hF hFLC ε q).hom =
      cohomologyPullbackWithCoefficients i R q ε.hom :=
  rfl

end Fibre

section Specialization

variable {A : Type u} [CommRing A] [IsStrictlyHenselianLocalRing A]
  {Ωη Ωs : Type u} [Field Ωη] [Field Ωs] [IsSepClosed Ωη] [IsSepClosed Ωs]
  {tη : Spec (.of Ωη) ⟶ Spec (.of A)} {ts : Spec (.of Ωs) ⟶ Spec (.of A)}
  {X Xη Xs : Scheme.{u}} {π : X ⟶ Spec (.of A)} [Smooth π] [IsProper π]
  {πη : Xη ⟶ Spec (.of Ωη)} {πs : Xs ⟶ Spec (.of Ωs)}
  {iη : Xη ⟶ X} {is : Xs ⟶ X}
  (sqη : IsPullback πη iη tη π) (sqs : IsPullback πs is ts π)
  {R : Type u} [CommRing R]
  {F : ModuleSheaf X R} {Fη : ModuleSheaf Xη R} {Fs : ModuleSheaf Xs R}
  [HasDerivedCategory.{wX} (ModuleSheaf X R)] [HasDerivedCategory.{wXt} (ModuleSheaf Xη R)]
  [HasDerivedCategory.{wYt} (ModuleSheaf Xs R)] [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
  {N : ℕ} (hN₀ : N ≠ 0) (hNA : IsUnit (N : Γ(Spec (.of A), ⊤)))
  (hF : N • 𝟙 F = 0) (hFLC : Scheme.IsSetFLC ((sheafLift R X).obj F))
  (εη : (inverseImage iη R).obj F ≅ Fη) (εs : (inverseImage is R).obj F ≅ Fs)
  (q : ℕ)

/-- Comparison between two geometric fibres via the cohomology of the model. In particular,
the fibres may lie over the generic and closed points of a strictly henselian trait. -/
def geometricSpecializationIso : (cohomology Xη R q).obj Fη ≅ (cohomology Xs R q).obj Fs :=
  (geometricFibreCohomologyIso sqη hN₀ hNA hF hFLC εη q).symm ≪≫
    geometricFibreCohomologyIso sqs hN₀ hNA hF hFLC εs q

@[reassoc (attr := simp)]
theorem cohomologyPullback_comp_geometricSpecializationIso :
    cohomologyPullbackWithCoefficients iη R q εη.hom ≫
        (geometricSpecializationIso sqη sqs hN₀ hNA hF hFLC εη εs q).hom =
      cohomologyPullbackWithCoefficients is R q εs.hom := by
  change cohomologyPullbackWithCoefficients iη R q εη.hom ≫
      (geometricFibreCohomologyIso sqη hN₀ hNA hF hFLC εη q).inv ≫
        cohomologyPullbackWithCoefficients is R q εs.hom = _
  rw [← geometricFibreCohomologyIso_hom sqη hN₀ hNA hF hFLC εη q, Iso.hom_inv_id_assoc]

end Specialization

section Pullback

variable {X Y Xt Yt : Scheme.{u}} {R : Type u} [CommRing R]
  [HasDerivedCategory.{wX} (ModuleSheaf X R)] [HasDerivedCategory.{wY} (ModuleSheaf Y R)]
  [HasDerivedCategory.{wXt} (ModuleSheaf Xt R)] [HasDerivedCategory.{wYt} (ModuleSheaf Yt R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- The two routes of a commuting square give equal cohomology pullbacks when their
composite coefficient maps agree under the inverse-image comparison. -/
theorem cohomologyPullbackWithCoefficients_square
    {f : Y ⟶ X} {ft : Yt ⟶ Xt} {i : Xt ⟶ X} {j : Yt ⟶ Y} (e : ft ≫ i = j ≫ f)
    {F : ModuleSheaf X R} {G : ModuleSheaf Y R}
    {Ft : ModuleSheaf Xt R} {Gt : ModuleSheaf Yt R}
    (a : (inverseImage f R).obj F ⟶ G) (at' : (inverseImage ft R).obj Ft ⟶ Gt)
    (b : (inverseImage i R).obj F ⟶ Ft) (c : (inverseImage j R).obj G ⟶ Gt)
    (h : (inverseImageCongr R e).inv.app F ≫ (inverseImageComp R i ft).inv.app F ≫
        (inverseImage ft R).map b ≫ at' =
      (inverseImageComp R f j).inv.app F ≫ (inverseImage j R).map a ≫ c)
    (q : ℕ) :
    cohomologyPullbackWithCoefficients i R q b ≫ cohomologyPullbackWithCoefficients ft R q at' =
      cohomologyPullbackWithCoefficients f R q a ≫ cohomologyPullbackWithCoefficients j R q c := by
  rw [cohomologyPullbackWithCoefficients_comp R i ft, cohomologyPullbackWithCoefficients_comp R f j,
    cohomologyPullbackWithCoefficients_congr R e, h]

end Pullback

end Langlands.Shimura.PEL.HarrisKottwitz
