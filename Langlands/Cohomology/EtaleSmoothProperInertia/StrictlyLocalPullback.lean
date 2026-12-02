import Langlands.Cohomology.EtaleSmoothProperInertia.LiftExt
import Langlands.Cohomology.EtaleSmoothProperInertia.TorsionSpecializationExt

/-!
# Étale cohomology pullback to the geometric generic fibre over a strictly henselian base
-/

noncomputable section

universe u wY wT wR

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian
open scoped AlgebraicGeometry.Etale
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections EtaleDerivedGlobalPullback
  EtaleCoefficientUniverseLift

set_option autoImplicit false

namespace Langlands.Cohomology.EtaleSmoothProperInertia

/-- **Smooth proper specialization in the Library's étale cohomology.** Let `A` be a strictly
henselian local ring, `π : Y ⟶ Spec A` smooth and proper, `t : Spec Ω ⟶ Spec A` a geometric point
with base change `h : Y_t ⟶ Y`, and `N ≠ 0` an integer invertible in `A`. Let `G` be an étale sheaf
of `R`-modules on `Y` killed by `N` whose lift to the universe `u + 1` has a finite locally
constant underlying sheaf of sets. Then the pullback `H^q(Y_ét, G) ⟶ H^q((Y_t)_ét, h^* G)` is
bijective in every degree. -/
theorem bijective_cohomologyPullback_app_of_smooth_of_isProper
    (A : Type u) [CommRing A] [IsStrictlyHenselianLocalRing A] {Ω : Type u} [Field Ω]
    [IsSepClosed Ω] {t : Spec (.of Ω) ⟶ Spec (.of A)} {Y Yt : Scheme.{u}}
    (π : Y ⟶ Spec (.of A)) [Smooth π] [IsProper π] {πt : Yt ⟶ Spec (.of Ω)} {h : Yt ⟶ Y}
    (sq : IsPullback πt h t π) (N : ℕ) (hN₀ : N ≠ 0)
    (hNA : IsUnit (N : Γ(Spec (.of A), ⊤))) (R : Type u) [CommRing R] (G : ModuleSheaf Y R)
    (hG : N • 𝟙 G = 0) (hlc : Scheme.IsSetFLC ((sheafLift R Y).obj G))
    [HasDerivedCategory.{wY} (ModuleSheaf Y R)] [HasDerivedCategory.{wT} (ModuleSheaf Yt R)]
    [HasDerivedCategory.{wR} (ModuleCat.{u} R)] (q : ℕ) :
    Function.Bijective ((cohomologyPullback h R q).app G) := by
  have : HasExt.{wY} (ModuleSheaf Y R) := hasExt_of_hasDerivedCategory _
  have : HasExt.{wT} (ModuleSheaf Yt R) := hasExt_of_hasDerivedCategory _
  refine bijective_cohomologyPullback_app_of_bijective_mapExactFunctor h R G (fun m => ?_) q
  rw [bijective_mapExactFunctor_inverseImage_iff_lift]
  have hF : N • 𝟙 ((Etale.sheafForget₂ (LiftRing R) Y).obj ((sheafLift R Y).obj G)) = 0 := by
    have := congrArg (fun φ => (Etale.sheafForget₂ (LiftRing R) Y).map ((sheafLift R Y).map φ)) hG
    simpa [Functor.map_nsmul] using this
  exact bijective_mapExactFunctor_upperStar_of_smooth_of_isProper_of_torsion A π sq N hN₀ hNA
    (LiftRing R) ((sheafLift R Y).obj G) hF hlc m

end Langlands.Cohomology.EtaleSmoothProperInertia
