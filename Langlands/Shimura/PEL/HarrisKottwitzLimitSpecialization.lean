import Langlands.Shimura.PEL.HarrisKottwitzSpecialization
import Mathlib.Algebra.Category.ModuleCat.Limits

/-! # Specialization of diagrams of torsion étale cohomology -/

noncomputable section

universe u v w wX wη ws wR

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
  EtaleCoefficientUniverseLift
open Langlands.Cohomology.EtaleSmoothProperInertia

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.PEL.HarrisKottwitz

variable {A : Type u} [CommRing A] [IsStrictlyHenselianLocalRing A]
  {X : Scheme.{u}} {π : X ⟶ Spec (.of A)} [Smooth π] [IsProper π]
  {R : Type u} [CommRing R]
  [HasDerivedCategory.{wX} (ModuleSheaf X R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]
  {J : Type v} [Category.{w} J]

section Fibre

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {t : Spec (.of Ω) ⟶ Spec (.of A)}
  {Xt : Scheme.{u}} {πt : Xt ⟶ Spec (.of Ω)} {i : Xt ⟶ X}
  (sq : IsPullback πt i t π)
  [HasDerivedCategory.{wη} (ModuleSheaf Xt R)]
  (T : J ⥤ ModuleSheaf X R) (N : J → ℕ)
  (hN₀ : ∀ j, N j ≠ 0) (hNA : ∀ j, IsUnit (N j : Γ(Spec (.of A), ⊤)))
  (hT : ∀ j, N j • 𝟙 (T.obj j) = 0)
  (hFLC : ∀ j, Scheme.IsSetFLC ((sheafLift R X).obj (T.obj j)))
  (q : ℕ)

/-- The restriction to a geometric fibre is an isomorphism of cohomology
diagrams for a diagram of locally constant torsion sheaves on the model. -/
def geometricFibreCohomologyNatIso :
    T ⋙ cohomology X R q ≅ T ⋙ inverseImage i R ⋙ cohomology Xt R q :=
  NatIso.ofComponents
    (fun j => geometricFibreCohomologyIso sq (hN₀ j) (hNA j) (hT j) (hFLC j) (Iso.refl _) q)
    (by
      intro j k f
      have h (G : ModuleSheaf X R) :
          cohomologyPullbackWithCoefficients i R q (𝟙 ((inverseImage i R).obj G)) =
            (cohomologyPullback i R q).app G := by
        unfold cohomologyPullbackWithCoefficients
        rw [CategoryTheory.Functor.map_id]
        exact Category.comp_id ((cohomologyPullback i R q).app G)
      simp only [Functor.comp_map, geometricFibreCohomologyIso_hom, Iso.refl_hom,
        h]
      exact cohomologyPullback_naturality i R q (T.map f))

end Fibre

section Specialization

variable {Ωη Ωs : Type u} [Field Ωη] [Field Ωs] [IsSepClosed Ωη] [IsSepClosed Ωs]
  {tη : Spec (.of Ωη) ⟶ Spec (.of A)} {ts : Spec (.of Ωs) ⟶ Spec (.of A)}
  {Xη Xs : Scheme.{u}} {πη : Xη ⟶ Spec (.of Ωη)} {πs : Xs ⟶ Spec (.of Ωs)}
  {iη : Xη ⟶ X} {is : Xs ⟶ X}
  (sqη : IsPullback πη iη tη π) (sqs : IsPullback πs is ts π)
  [HasDerivedCategory.{wη} (ModuleSheaf Xη R)] [HasDerivedCategory.{ws} (ModuleSheaf Xs R)]
  (T : J ⥤ ModuleSheaf X R) (N : J → ℕ)
  (hN₀ : ∀ j, N j ≠ 0) (hNA : ∀ j, IsUnit (N j : Γ(Spec (.of A), ⊤)))
  (hT : ∀ j, N j • 𝟙 (T.obj j) = 0)
  (hFLC : ∀ j, Scheme.IsSetFLC ((sheafLift R X).obj (T.obj j)))
  (q : ℕ)

local notation "Hη" => T ⋙ inverseImage iη R ⋙ cohomology Xη R q
local notation "Hs" => T ⋙ inverseImage is R ⋙ cohomology Xs R q

/-- The fibre comparisons commute with all morphisms of a diagram of model
coefficients, even when the annihilator varies among its objects. -/
def geometricSpecializationNatIso : Hη ≅ Hs :=
  (geometricFibreCohomologyNatIso sqη T N hN₀ hNA hT hFLC q).symm ≪≫
    geometricFibreCohomologyNatIso sqs T N hN₀ hNA hT hFLC q

@[simp]
theorem geometricSpecializationNatIso_hom_app (j : J) :
    (geometricSpecializationNatIso sqη sqs T N hN₀ hNA hT hFLC q).hom.app j =
      (geometricSpecializationIso sqη sqs (hN₀ j) (hNA j) (hT j) (hFLC j)
        (Iso.refl _) (Iso.refl _) q).hom :=
  rfl

variable [HasLimitsOfShape J (ModuleCat.{u} R)]

/-- Smooth proper specialization commutes with the transition maps and
therefore identifies the limits of the two fibre cohomology diagrams. -/
def geometricSpecializationLimitIso : limit Hη ≅ limit Hs :=
  lim.mapIso (geometricSpecializationNatIso sqη sqs T N hN₀ hNA hT hFLC q)

local notation "specialization" => geometricSpecializationLimitIso sqη sqs T N hN₀ hNA hT hFLC q

/-- Endomorphisms of the two diagrams that agree under specialization at each
object also agree under specialization on their limits. -/
theorem geometricSpecializationLimitIso_intertwines (gη : Hη ⟶ Hη) (gs : Hs ⟶ Hs)
    (h : ∀ j, gη.app j ≫
        (geometricSpecializationIso sqη sqs (hN₀ j) (hNA j) (hT j) (hFLC j)
          (Iso.refl _) (Iso.refl _) q).hom =
      (geometricSpecializationIso sqη sqs (hN₀ j) (hNA j) (hT j) (hFLC j)
        (Iso.refl _) (Iso.refl _) q).hom ≫ gs.app j) :
    limMap gη ≫ (specialization).hom = (specialization).hom ≫ limMap gs := by
  let e := geometricSpecializationNatIso sqη sqs T N hN₀ hNA hT hFLC q
  have hn : gη ≫ e.hom = e.hom ≫ gs := by
    ext1
    funext j
    simpa only [e, NatTrans.comp_app, geometricSpecializationNatIso_hom_app] using h j
  change lim.map gη ≫ lim.map e.hom = lim.map e.hom ≫ lim.map gs
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hn]

end Specialization

end Langlands.Shimura.PEL.HarrisKottwitz
