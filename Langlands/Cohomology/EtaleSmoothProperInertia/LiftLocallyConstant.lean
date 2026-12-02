import Langlands.Cohomology.EtaleSmoothProperInertia.LiftExt
import Langlands.Cohomology.EtaleFiniteness.ProperStatement
import Langlands.Geometry.EtaleInverseImageRestriction
import WeilConjectures.SixFunctors.ProEtale.Comparison.UniversalCoverSetFLC
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.Stalk
import WeilConjectures.ConstructibleSheaf.Pullback
import WeilConjectures.ConstructibleSheaf.FiniteEtalePushforward

/-!
# Finite local constancy of the coefficient lift
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped AlgebraicGeometry.Etale
open Langlands.Geometry EtaleInverseImage EtaleDerivedSections EtaleCoefficientUniverseLift

set_option autoImplicit false

namespace Langlands.Cohomology.EtaleSmoothProperInertia

variable (R : Type u) [CommRing R]

/-- The lift of a constant sheaf is the constant sheaf on the lifted module. -/
def sheafLiftConstantSheafIso (X : Scheme.{u}) (M : ModuleCat.{u} R) :
    (sheafLift R X).obj ((constantSheaf X.smallEtaleTopology (ModuleCat.{u} R)).obj M) ≅
      (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R))).obj
        ((coefficientLift R).obj M) :=
  ((sheafComposeNatIso X.smallEtaleTopology (coefficientLift R)
      (sheafificationAdjunction _ _) (sheafificationAdjunction _ _)).app
        ((Functor.const _).obj M)).symm

variable {X : Scheme.{u}}

/-- On an étale `U ⟶ X` trivializing a sheaf `𝓜` of `R`-modules, the pullback of the lift of
`𝓜` is the constant sheaf on the lifted module. -/
def upperStarSheafLiftIsoConstant (𝓜 : ModuleSheaf X R) (U : X.Etale) (M : ModuleCat.{u} R)
    (e : (haveI : Etale U.hom := U.prop
      (EtalePullback.restriction U.hom (ModuleCat.{u} R)).obj 𝓜) ≅
        (constantSheaf U.left.smallEtaleTopology (ModuleCat.{u} R)).obj M) :
    (U.hom)^*[ModuleCat.{u + 1} (LiftRing R)].obj ((sheafLift R X).obj 𝓜) ≅
      (constantSheaf U.left.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R))).obj
        ((coefficientLift R).obj M) :=
  haveI : Etale U.hom := U.prop
  ((inverseImageLiftUpperStarIso R U.hom).app 𝓜).symm ≪≫
    (sheafLift R U.left).mapIso ((inverseImageIsoRestriction U.hom R).app 𝓜 ≪≫ e) ≪≫
    sheafLiftConstantSheafIso R U.left M

/-- **The lift of a finite locally constant sheaf is set-finite locally constant.** If an étale
sheaf `𝓜` of `R`-modules is étale locally constant with finite values (the Library's
`IsFiniteLocallyConstantEtaleSheaf`), the underlying sheaf of sets of its lift to the universe
`u + 1` is finite locally constant. -/
theorem isSetFLC_sheafLift (𝓜 : ModuleSheaf X R)
    (h𝓜 : Langlands.Cohomology.IsFiniteLocallyConstantEtaleSheaf 𝓜) :
    Scheme.IsSetFLC ((sheafLift R X).obj 𝓜) := by
  choose U M hx hfin e using h𝓜
  have e' := fun x => (e x).some
  let 𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage X :=
    Scheme.Cover.mkOfCovers X (fun x => (U x).left) (fun x => (U x).hom)
      (fun x => by obtain ⟨y, hy⟩ := hx x; exact ⟨x, y, hy⟩) (fun x => (U x).prop)
  refine ⟨⟨𝒰, fun x => ?_⟩, ⟨fun Ω _ _ s => ?_⟩⟩
  · have hc : ((U x).hom)^*[ModuleCat.{u + 1} (LiftRing R)].obj
        ((sheafLift R X).obj 𝓜) |>.IsConstant (U x).left.smallEtaleTopology :=
      Sheaf.isConstant_of_iso _ (upperStarSheafLiftIsoConstant R 𝓜 (U x) (M x) (e' x))
    have hc' := (Scheme.isConstant_over_iff_upperStar _ (U x) ((sheafLift R X).obj 𝓜)).2 hc
    exact inferInstanceAs (((sheafCompose _ (CategoryTheory.forget _)).obj
      (((sheafLift R X).obj 𝓜).over (U x))).IsConstant _)
  · generalize hxs : s (IsLocalRing.closedPoint Ω) = x
    obtain ⟨s', hs'⟩ := Scheme.exists_comp_eq_of_etale (U x).hom s (hxs ▸ hx x)
    subst hs'
    have := hfin x
    have : PreservesFilteredColimitsOfSize.{u, u}
        (CategoryTheory.forget (ModuleCat.{u + 1} (LiftRing R))) :=
      preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
    have h₀ : Finite ((coefficientLift R).obj (M x)) := Finite.of_equiv _ Equiv.ulift.symm
    have h₁ : Finite (((Scheme.pointSmallEtale s').sheafFiber
        (A := ModuleCat.{u + 1} (LiftRing R))).obj
          ((constantSheaf (U x).left.smallEtaleTopology (ModuleCat.{u + 1} (LiftRing R))).obj
            ((coefficientLift R).obj (M x)))) :=
      @Finite.of_equiv _ _ h₀
        ((Scheme.pointSmallEtale s').sheafFiberConstantSheafIso (A := ModuleCat.{u + 1} (LiftRing R))
          ((coefficientLift R).obj (M x))).symm.toLinearEquiv.toEquiv
    have h₂ : Finite (((Scheme.pointSmallEtale s').sheafFiber
        (A := ModuleCat.{u + 1} (LiftRing R))).obj
          (((U x).hom)^*[ModuleCat.{u + 1} (LiftRing R)].obj ((sheafLift R X).obj 𝓜))) :=
      @Finite.of_equiv _ _ h₁ ((Scheme.pointSmallEtale s').sheafFiber.mapIso
        (upperStarSheafLiftIsoConstant R 𝓜 (U x) (M x) (e' x))).symm.toLinearEquiv.toEquiv
    have h₃ : Finite (((Scheme.pointSmallEtale (s' ≫ (U x).hom)).sheafFiber
        (A := ModuleCat.{u + 1} (LiftRing R))).obj ((sheafLift R X).obj 𝓜)) :=
      @Finite.of_equiv _ _ h₂ ((Etale.upperStarCompSheafFiberIso (ModuleCat.{u + 1} (LiftRing R))
        (U x).hom s').app ((sheafLift R X).obj 𝓜)).toLinearEquiv.toEquiv
    rw [ConcreteCategory.isFinitelyGenerated_iff_finite]
    exact @Finite.of_equiv _ _ h₃ (((Scheme.pointSmallEtale (s' ≫ (U x).hom)).sheafFiberCompIso
      (CategoryTheory.forget (ModuleCat.{u + 1} (LiftRing R)))).app
        ((sheafLift R X).obj 𝓜)).symm.toEquiv

end Langlands.Cohomology.EtaleSmoothProperInertia
