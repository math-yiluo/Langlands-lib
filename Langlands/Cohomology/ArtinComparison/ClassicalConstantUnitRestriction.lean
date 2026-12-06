import Langlands.Cohomology.ArtinComparison.InverseImageAssociated
import Langlands.Cohomology.ArtinComparison.ClassicalRestrictionAdjunction
import Langlands.Shimura.Coefficients.SiteConstantUnitSquare
import Langlands.Geometry.EtaleConstantPullback

/-! # Restriction and evaluation of the classical unit on constants -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Shimura.Coefficients Langlands.Shimura.Coefficients.SiteInverseImage
open Langlands.Geometry.EtalePullback

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.ArtinComparison

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R
set_option hygiene false in
local notation "J(" X ")" => (X : Over (Spec (.of ℂ))).left.smallEtaleTopology
set_option hygiene false in
local notation "T(" X ")" => TopCat.LocalHomeomorphOver.topology (complexPoints X)
set_option hygiene false in
local notation "A(" X ")" => classicalSiteMap X
set_option hygiene false in
local notation "push(" X ")" => (A(X)).sheafPushforwardContinuous Mod J(X) T(X)

private instance classicalLocalHomeomorphHasSheafify : HasSheafify T(X) Mod :=
  Functor.IsDenseSubsite.hasSheafify_of_isEquivalence (Opens.grothendieckTopology (complexPoints X))
    T(X) (TopCat.LocalHomeomorphOver.opensInclusion (complexPoints X))

/-- The constant unit of the classical adjunction on the site of local homeomorphisms. -/
def classicalConstantUnit (M : Mod) :
    (constantSheaf J(X) Mod).obj M ⟶ (push(X)).obj ((constantSheaf T(X) Mod).obj M) :=
  inverseImageConstantUnit (A(X)) R (inverseImageLocalHomeomorphAdjunction X R)
    terminalIsTerminal (terminalIsTerminal.isTerminalObj (A(X))) M

set_option hygiene false in
local notation "η(" X ")" => classicalConstantUnit X R

/-- The classical map on constant sheaves extends the unit on constant presheaves. -/
@[reassoc]
theorem classicalConstantUnit_toSheafify (M : Mod) :
    toSheafify J(X) ((Functor.const X.left.Etaleᵒᵖ).obj M) ≫ (η(X) M).hom =
      Functor.whiskerLeft (A(X)).op
        (toSheafify T(X) ((Functor.const (TopCat.LocalHomeomorphOver (complexPoints X))ᵒᵖ).obj M)) :=
  inverseImageConstantUnit_toSheafify (A(X)) R (inverseImageLocalHomeomorphAdjunction X R)
    terminalIsTerminal (terminalIsTerminal.isTerminalObj (A(X))) M

variable (U : X.left.Etale)

set_option hygiene false in
local notation "Y" => ((complexEtaleOver X).obj U).left
set_option hygiene false in
local notation "Q" => TopCat.LocalHomeomorphOver.post ((A(X)).obj U).hom ((A(X)).obj U).prop
set_option hygiene false in
local notation "post" => siteMap U.hom

private instance classicalConstantUnit_locallyOfFiniteType : LocallyOfFiniteType (Y).hom :=
  inferInstanceAs (LocallyOfFiniteType (U.hom ≫ X.hom))

local instance classicalConstantPostLeftAdjoint : (Q).IsLeftAdjoint :=
  (TopCat.LocalHomeomorphOver.postPullbackAdjunction ((A(X)).obj U).hom ((A(X)).obj U).prop).isLeftAdjoint

local instance classicalConstantPostContinuous : (Q).IsContinuous T(Y) T(X) :=
  TopCat.LocalHomeomorphOver.post_isContinuous ((A(X)).obj U).hom ((A(X)).obj U).prop

local instance classicalConstantPostCocontinuous : (Q).IsCocontinuous T(Y) T(X) :=
  TopCat.LocalHomeomorphOver.post_isCocontinuous ((A(X)).obj U).hom ((A(X)).obj U).prop

local instance classicalConstantEtalePostContinuous : (post).IsContinuous J(Y) J(X) :=
  siteMap_isContinuous U.hom

local instance classicalConstantTargetContinuous : (A(Y)).IsContinuous J(Y) T(Y) :=
  inferInstanceAs ((classicalSiteMap Y).IsContinuous (Y).left.smallEtaleTopology
    (TopCat.LocalHomeomorphOver.topology (complexPoints Y)))

set_option hygiene false in
local notation "Q*" => (Q).sheafPushforwardContinuous Mod T(Y) T(X)
set_option hygiene false in
local notation "Ξ" => siteDirectImageSquareIso (J := J(X)) (J' := J(Y))
  (S := T(X)) (S' := T(Y)) (F := A(X)) (G := A(Y)) (E := post) (P := Q)
  (classicalSiteMapPostIso X U) R

/-- On the site of local homeomorphisms the restriction of constant
coefficients along the étale chart is again constant. -/
def classicalConstantRestrictionIso :
    constantSheaf T(X) Mod ⋙ Q* ≅ constantSheaf T(Y) Mod :=
  directImageConstantIso (J := T(Y)) (S := T(X)) (Q) R

/-- Classical constant units commute with restriction to an étale object. -/
theorem classicalConstantUnit_restriction (M : Mod) :
    (restriction U.hom Mod).map (η(X) M) ≫
        (Ξ).hom.app ((constantSheaf T(X) Mod).obj M) ≫
        (push(Y)).map ((classicalConstantRestrictionIso X R U).hom.app M) =
      ((constantPullbackIso U.hom Mod).hom.app M) ≫ η(Y) M := by
  exact constantUnit_siteDirectImageSquare (J := J(X)) (J' := J(Y)) (S := T(X)) (S' := T(Y))
    (F := A(X)) (G := A(Y)) (E := post) (P := Q)
    (classicalSiteMapPostIso X U) R M
    ((constantPullbackIso U.hom Mod).app M) ((classicalConstantRestrictionIso X R U).app M)
    (η(X) M) (η(Y) M) (constantPullbackIso_hom_unit U.hom Mod M)
    (directImageConstantIso_hom_toSheafify (J := T(Y)) (S := T(X)) (Q) R M)
    (classicalConstantUnit_toSheafify X R M) (classicalConstantUnit_toSheafify Y R M)

end Langlands.Cohomology.ArtinComparison
