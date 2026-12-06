import Langlands.Cohomology.ArtinComparison.ClassicalLocalHomeomorphRestriction
import Langlands.Shimura.Coefficients.SiteProductUnitSquare
import Langlands.Shimura.Coefficients.EtaleTransportCommonProduct

/-! # Classical transport on the product sections of a common cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Shimura.Coefficients Langlands.Shimura.Coefficients.SiteInverseImage
open Langlands.Geometry.EtalePullback
open Langlands.Geometry.EtaleDerivedSections (ModuleSheaf)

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

set_option hygiene false in
local notation "E(" X ")" => TopCat.LocalHomeomorphOver.opensSheafEquiv (complexPoints X) Mod
set_option hygiene false in
local notation "L(" X ")" => inverseImage X R ⋙ (E(X)).functor
set_option hygiene false in
local notation "adj(" X ")" => inverseImageLocalHomeomorphAdjunction X R

set_option hygiene false in
local notation "CC(" X ")" => constantSheaf T(X) Mod
set_option hygiene false in
local notation "CE(" X ")" => constantSheaf J(X) Mod
set_option hygiene false in
local notation "η(" X "," V ")" => classicalConstantUnit X R V
set_option hygiene false in
local notation "PU(" X "," V "," M ")" => siteProductUnit (J := J(X)) (S := T(X)) (A(X)) R V η(X,M)

private theorem classicalConstantUnit_naturality {M N : Mod} (c : M ⟶ N) :
    (CE(X)).map c ≫ η(X,N) = η(X,M) ≫ (push(X)).map ((CC(X)).map c) := by
  let ht := terminalIsTerminal (C := X.left.Etale)
  let ht' := ht.isTerminalObj (A(X))
  let e := SiteInverseImage.inverseImageConstantIso (A(X)) R adj(X) ht ht'
  change (CE(X)).map c ≫ ((adj(X)).homEquiv _ _) (e.hom.app N) =
    ((adj(X)).homEquiv _ _) (e.hom.app M) ≫ (push(X)).map ((CC(X)).map c)
  rw [← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
  exact congrArg (((adj(X)).homEquiv _ _)) (e.hom.naturality c)

set_option hygiene false in
local notation "AS(" X "," Y "," M ")" => (etaleAssociatedFunctor (X : Over (Spec (.of ℂ))).left Y).obj M
set_option hygiene false in
local notation "AC(" X "," Y "," M ")" => (constantAssociatedFunctor T(X) Y).obj M
set_option hygiene false in
local notation "ιE(" X "," V "," N ")" => etaleAssociatedInclusion (X : Over (Spec (.of ℂ))).left V N
set_option hygiene false in
local notation "ιC(" X "," V "," N ")" =>
  inclusion T(X) V (((CC(X)).mapAction _).obj N)

/-- The Artin unit for an associated sheaf acts on its product sections
by the constant unit and the product comparison. -/
@[reassoc]
theorem classicalAssociatedUnit_inclusion {G : Type} [Group G] (V : Action X.left.Etale G)
    (hV : IsFiniteGeometricTorsor X.left V) (M : Action Mod G) :
    (adj(X)).unit.app AS(X,V,M) ≫ (push(X)).map
        ((inverseImageAssociatedIso X R V hV).hom.app M ≫ ιC(X,((A(X)).mapAction G).obj V,M)) =
      ιE(X,V,M) ≫ PU(X,V.V,M.V) := by
  simp only [Functor.map_comp]
  exact inverseImageConstantAssociatedMap_unit_inclusion (A(X)) R adj(X)
    terminalIsTerminal (terminalIsTerminal.isTerminalObj (A(X))) V M

variable (U : X.left.Etale)

set_option hygiene false in
local notation "Y" => ((complexEtaleOver X).obj U).left
set_option hygiene false in
local notation "Q" => TopCat.LocalHomeomorphOver.post ((A(X)).obj U).hom ((A(X)).obj U).prop
set_option hygiene false in
local notation "post" => siteMap U.hom

private instance classicalLocalRestrictionUnit_locallyOfFiniteType : LocallyOfFiniteType (Y).hom :=
  inferInstanceAs (LocallyOfFiniteType (U.hom ≫ X.hom))

local instance classicalTransportPostContinuous : (Q).IsContinuous T(Y) T(X) :=
  TopCat.LocalHomeomorphOver.post_isContinuous ((A(X)).obj U).hom ((A(X)).obj U).prop

local instance classicalTransportEtalePostContinuous : (post).IsContinuous J(Y) J(X) :=
  siteMap_isContinuous U.hom

local instance classicalTransportTargetContinuous : (A(Y)).IsContinuous J(Y) T(Y) :=
  inferInstanceAs ((classicalSiteMap Y).IsContinuous (Y).left.smallEtaleTopology
    (TopCat.LocalHomeomorphOver.topology (complexPoints Y)))

set_option hygiene false in
local notation "Q*" => (Q).sheafPushforwardContinuous Mod T(Y) T(X)
set_option hygiene false in
local notation "Ξ" => siteDirectImageSquareIso (J := J(X)) (J' := J(Y))
  (S := T(X)) (S' := T(Y)) (F := A(X)) (G := A(Y)) (E := post) (P := Q)
  (classicalSiteMapPostIso X U) R

variable {G H : Type} [Group G] [Group H]
  {V : Action X.left.Etale G} {V' : Action (Y).left.Etale H}
  {M : Action Mod G} {M' : Action Mod H}
  (hV : IsFiniteGeometricTorsor X.left V) (hV' : IsFiniteGeometricTorsor (Y).left V')
  (t : EtaleTransportDatum (R := R) U.hom V V' M M')

set_option hygiene false in
local notation "θ" => classicalSiteMapPostIso X U
set_option hygiene false in
local notation "Vcl" => ((A(X)).mapAction G).obj V
set_option hygiene false in
local notation "Wcl" => ((A(Y)).mapAction H).obj V'
set_option hygiene false in
local notation "Bcl" => (A(Y)).obj t.cover.V
set_option hygiene false in
local notation "E*" => restriction U.hom Mod
set_option hygiene false in
local notation "ξ" => classicalLocalHomeomorphRestrictionIso X R U
set_option hygiene false in
local notation "valOld" => (inverseImageAssociatedIso X R V hV).app M
set_option hygiene false in
local notation "valNew" => (inverseImageAssociatedIso Y R V' hV').app M'

/-- The common cover, viewed by postcomposition as a chart on the classical
source, maps to its analytic coefficient cover. -/
def classicalTransportSourceOnCover : (Q).obj Bcl ⟶ (Vcl).V :=
  (θ).inv.app t.cover.V ≫ (A(X)).map t.toSourcePost

/-- Classical transport on associated coefficients, in the restriction convention
on the local-homeomorphism sites. -/
def classicalAssociatedTransportMap :
    (Q*).obj AC(X,Vcl,M) ⟶ AC(Y,Wcl,M') :=
  (Q*).map (valOld).inv ≫ (ξ).hom.app AS(X,V,M) ≫
    (L(Y)).map (t.sheafMap hV') ≫ (valNew).hom

set_option hygiene false in
local notation "β" => ((constantPullbackIso U.hom Mod).hom.app M.V)
set_option hygiene false in
local notation "γ" => ((classicalConstantRestrictionIso X R U).hom.app M.V)
set_option hygiene false in
local notation "δE" => (CE(Y)).map t.coefficient
set_option hygiene false in
local notation "δC" => (CC(Y)).map t.coefficient
set_option hygiene false in
local notation "Qe" => productSheaf (R := R) J(Y) t.cover.V
set_option hygiene false in
local notation "Qc" => productSheaf (R := R) T(Y) Bcl
set_option hygiene false in
local notation "pE" => sitePostProductSheafMap (S := J(X)) (S' := J(Y)) (siteMap U.hom) R
  t.toSourcePost ((CE(X)).obj M.V)
set_option hygiene false in
local notation "pC" => sitePostProductSheafMap (Q) R
  (classicalTransportSourceOnCover X R U t) ((CC(X)).obj M.V)

set_option maxHeartbeats 2000000 in
/-- Analytifying coefficient transport preserves the formula on product
sections of the common cover. -/
theorem classicalAssociatedTransportMap_commonProduct :
    classicalAssociatedTransportMap X R U (hV := hV) (hV' := hV') t ≫ ιC(Y,Wcl,M') ≫
        coverPullback T(Y) ((A(Y)).map t.toTarget) ((CC(Y)).obj M'.V) =
      (Q*).map ιC(X,Vcl,M) ≫ pC ≫ (Qc).map (γ) ≫ (Qc).map δC := by
  let D := AS(X,V,M)
  let D' := AS(Y,V',M')
  let i := ιC(X,Vcl,M)
  let j := ιC(Y,Wcl,M')
  let a := (A(Y)).map t.toTarget
  let extra := coverPullback T(Y) a ((CC(Y)).obj M'.V)
  let aE := coverPullback J(Y) t.toTarget ((CE(Y)).obj M'.V)
  let Jc := ((ξ).inv.app D) ≫ (Q*).map (valOld).hom
  have htarget : (adj(Y)).unit.app D' ≫ (push(Y)).map ((valNew).hom ≫ j ≫ extra) =
      ιE(Y,V',M') ≫ aE ≫ PU(Y,t.cover.V,M'.V) := by
    rw [← Category.assoc (valNew).hom, Functor.map_comp, ← Category.assoc]
    erw [classicalAssociatedUnit_inclusion Y R V' hV' M', Category.assoc]
    exact congrArg (ιE(Y,V',M') ≫ ·)
      (siteProductUnit_coverPullback (A(Y)) R t.toTarget η(Y,M'.V)).symm
  have hunit : (adj(Y)).unit.app ((E*).obj D) ≫ (push(Y)).map ((ξ).inv.app D) =
      (E*).map ((adj(X)).unit.app D) ≫ (Ξ).hom.app ((L(X)).obj D) := by
    rw [← classicalLocalHomeomorphRestrictionIso_unit X R U D, Category.assoc, Category.assoc,
      ← Functor.map_comp, Iso.hom_inv_id_app]
    erw [(push(Y)).map_id, Category.comp_id]
  have hsource : (E*).map ((adj(X)).unit.app D) ≫ (Ξ).hom.app ((L(X)).obj D) ≫
      (push(Y)).map ((Q*).map ((valOld).hom ≫ i)) =
    (E*).map (ιE(X,V,M)) ≫ (E*).map PU(X,V.V,M.V) ≫
      (Ξ).hom.app ((productSheaf T(X) (Vcl).V).obj ((CC(X)).obj M.V)) := by
    let z := (valOld).hom ≫ i
    have hz := (Ξ).hom.naturality z
    simp only [Functor.comp_map] at hz
    erw [← hz, ← Functor.map_comp_assoc, classicalAssociatedUnit_inclusion X R V hV M,
      Functor.map_comp, Category.assoc]
  have hp := siteProductUnit_square (J := J(X)) (J' := J(Y)) (S := T(X)) (S' := T(Y))
    (G := A(Y)) (E := post) (P := Q) (A(X)) R (θ) t.toSourcePost (β) (γ) η(X,M.V) η(Y,M.V)
    (classicalConstantUnit_restriction X R U M.V)
  have hc := siteProductUnit_naturality (A(Y)) R t.cover.V η(Y,M.V) η(Y,M'.V)
    δE δC (classicalConstantUnit_naturality Y R t.coefficient)
  apply (cancel_epi Jc).mp
  change (Jc ≫ (Q*).map (valOld).inv ≫ (ξ).hom.app D ≫
    (L(Y)).map (t.sheafMap hV') ≫ (valNew).hom) ≫ j ≫ extra = _
  dsimp only [Jc]
  simp only [Category.assoc]
  erw [← Functor.map_comp_assoc, Iso.hom_inv_id, (Q*).map_id, Category.id_comp,
    Iso.inv_hom_id_app_assoc]
  apply ((adj(Y)).homEquiv _ _).injective
  erw [Adjunction.homEquiv_naturality_left]
  simp only [Adjunction.homEquiv_unit]
  erw [htarget]
  simp only [Functor.map_comp]
  erw [reassoc_of% hunit,
    ← (push(Y)).map_comp_assoc ((Q*).map (valOld).hom) ((Q*).map i),
    ← (Q*).map_comp, reassoc_of% hsource]
  let c := (push(Y)).map ((Qc).map δC)
  let v := (E*).map (ιE(X,V,M)) ≫ pE ≫ (Qe).map (β)
  calc
    _ = v ≫ (Qe).map δE ≫ PU(Y,t.cover.V,M'.V) := by
      simp only [v, Category.assoc]
      exact t.sheafMap_commonProductMap_assoc hV' PU(Y,t.cover.V,M'.V)
    _ = v ≫ PU(Y,t.cover.V,M.V) ≫ c := congrArg (v ≫ ·) hc
    _ = _ := by
      have he := congrArg (fun k => (E*).map (ιE(X,V,M)) ≫ k ≫ c) hp.symm
      simp only [v, c, Category.assoc, Functor.map_comp] at he ⊢
      exact he

end Langlands.Cohomology.ArtinComparison
