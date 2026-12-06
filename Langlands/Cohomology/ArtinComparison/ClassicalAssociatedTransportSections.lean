import Langlands.Cohomology.ArtinComparison.ClassicalAssociatedTransport
import Langlands.Shimura.Coefficients.TopologicalAssociatedSections
import Langlands.Topology.LocalHomeomorphConstantPost

/-! # Values of a classical transport section on a common cover -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Shimura.Coefficients
open Langlands.Shimura.Coefficients.SiteInverseImage
open Langlands.Geometry.EtalePullback
open TopCat.LocalHomeomorphOver

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Cohomology.ArtinComparison

private theorem constantAssociatedSectionFunction_inclusion {T : TopCat} (R : Type) [CommRing R]
    [HasSheafify (topology T) (ModuleCat.{0} R)] {G : Type} [Group G]
    (V : Action T.LocalHomeomorphOver G) (M : Action (ModuleCat.{0} R) G) (O : T.LocalHomeomorphOver)
    (s : ((constantAssociatedFunctor (topology T) V).obj M).obj.obj (op O)) :
    constantAssociatedSectionFunction R V M O s =
      ((constantSheafLocallyConstantIso T R).hom.app M.V).hom.app (op (V.V ⨯ O))
        ((inclusion (topology T) V
          (((constantSheaf (topology T) (ModuleCat.{0} R)).mapAction G).obj M)).hom.app (op O) s) := by
  let β := ((Functor.mapActionCongr G (constantSheafLocallyConstantIso T R)).hom.app M)
  let F := ((locallyConstantSheaf T R).mapAction G).obj M
  have h := topologicalAssociatedSectionsIso_hom_subtype R V M O
  have he := congrArg (fun r => r.hom.app (op O) s) (inclusion_natural (topology T) V β)
  change ((topologicalAssociatedSectionsIso R V M O).hom
    (((associatedFunctor (topology T) V).map β).hom.app (op O) s)).val = _
  change ((inclusion (topology T) V F).hom.app (op O)
      (((associatedFunctor (topology T) V).map β).hom.app (op O) s)) = _ at he
  exact (ConcreteCategory.congr_hom h _).trans he

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]
  (U : X.left.Etale)

set_option hygiene false in
local notation "Mod" => ModuleCat.{0} R
set_option hygiene false in
local notation "T(" X ")" => topology (complexPoints X)
set_option hygiene false in
local notation "A(" X ")" => classicalSiteMap X
set_option hygiene false in
local notation "Y" => ((complexEtaleOver X).obj U).left
set_option hygiene false in
local notation "Q" => TopCat.LocalHomeomorphOver.post ((A(X)).obj U).hom ((A(X)).obj U).prop

private instance classicalTransportSections_locallyOfFiniteType : LocallyOfFiniteType (Y).hom :=
  inferInstanceAs (LocallyOfFiniteType (U.hom ≫ X.hom))

variable {G H : Type} [Group G] [Group H]
  {V : Action X.left.Etale G} {V' : Action (Y).left.Etale H}
  {M : Action Mod G} {M' : Action Mod H}
  (hV : IsFiniteGeometricTorsor X.left V) (hV' : IsFiniteGeometricTorsor (Y).left V')
  (t : EtaleTransportDatum (R := R) U.hom V V' M M')

set_option hygiene false in
local notation "Vcl" => ((A(X)).mapAction G).obj V
set_option hygiene false in
local notation "Wcl" => ((A(Y)).mapAction H).obj V'
set_option hygiene false in
local notation "Bcl" => (A(Y)).obj t.cover.V
set_option hygiene false in
local notation "AC(" X "," V "," M ")" => (constantAssociatedFunctor T(X) V).obj M
set_option hygiene false in
local notation "CC(" X ")" => constantSheaf T(X) Mod
set_option hygiene false in
local notation "ι(" X "," V "," M ")" => inclusion T(X) V (((CC(X)).mapAction _).obj M)
set_option hygiene false in
local notation "LC(" X "," M ")" => (constantSheafLocallyConstantIso (complexPoints X) R).hom.app M
set_option hygiene false in
local notation "φ" => classicalAssociatedTransportMap X R U (hV := hV) (hV' := hV') t
set_option hygiene false in
local notation "γ" => (classicalConstantRestrictionIso X R U).hom.app M.V
set_option hygiene false in
local notation "sourceMap" => classicalTransportSourceOnCover X R U t

/-- On a point of the common cover of a classical chart, the transported
value is the coefficient morphism applied at the corresponding source point. -/
theorem classicalAssociatedTransportMap_value
    (O : (complexPoints Y).LocalHomeomorphOver)
    (s : AC(X,Vcl,M).obj.obj (op ((Q).obj O)))
    (x : (Bcl ⨯ O).left) :
    constantAssociatedSectionFunction R Wcl M' O ((φ).hom.app (op O) s)
      ((prod.map ((A(Y)).map t.toTarget) (𝟙 O)).left x) =
    t.coefficient (constantAssociatedSectionFunction R Vcl M ((Q).obj O) s
      ((sitePostProductHom (Q) sourceMap O).left x)) := by
  let D := Bcl ⨯ O
  let z := sitePostProductHom (Q) sourceMap O
  let w := prod.map ((A(Y)).map t.toTarget) (𝟙 O)
  let p := (ι(X,Vcl,M)).hom.app (op ((Q).obj O)) s
  let q := (ι(Y,Wcl,M')).hom.app (op O) ((φ).hom.app (op O) s)
  let g := ((CC(Y)).map t.coefficient).hom.app (op D)
  let r := ((CC(X)).obj M.V).obj.map z.op p
  let u := (γ).hom.app (op D) r
  let α := (LC(X,M.V)).hom
  let β := (LC(Y,M.V)).hom
  let β' := (LC(Y,M'.V)).hom
  have h := congrArg (fun a => a.hom.app (op O) s)
    (classicalAssociatedTransportMap_commonProduct X R U (hV := hV) (hV' := hV') t)
  change ((CC(Y)).obj M'.V).obj.map w.op q = g u at h
  have ht := NatTrans.naturality_apply β' w.op q
  have hs := NatTrans.naturality_apply α z.op p
  have hc := congrArg (fun a => a.hom.app (op D) u)
    ((constantSheafLocallyConstantIso (complexPoints Y) R).hom.naturality t.coefficient)
  have he := congrArg (fun a => a.hom.app (op D) r)
    (constantSheafLocallyConstantIso_post R ((A(X)).obj U).hom ((A(X)).obj U).prop M.V)
  rw [constantAssociatedSectionFunction_inclusion, constantAssociatedSectionFunction_inclusion]
  let q' : LocallyConstant (((Wcl).V ⨯ O).left) M'.V := β'.app (op ((Wcl).V ⨯ O)) q
  let p' : LocallyConstant (((Vcl).V ⨯ (Q).obj O).left) M.V :=
    α.app (op ((Vcl).V ⨯ (Q).obj O)) p
  let evalTarget (v : ((CC(Y)).obj M'.V).obj.obj (op D)) : LocallyConstant D.left M'.V :=
    β'.app (op D) v
  let u' : LocallyConstant D.left M.V := β.app (op D) u
  let r' : LocallyConstant D.left M.V := α.app (op ((Q).obj D)) r
  change q' (w.left x) = t.coefficient (p' (z.left x))
  calc
    _ = evalTarget (((CC(Y)).obj M'.V).obj.map w.op q) x :=
      congrArg (fun a : LocallyConstant D.left M'.V => a x) ht.symm
    _ = evalTarget (g u) x := congrArg (fun a => evalTarget a x) h
    _ = t.coefficient (u' x) := congrArg (fun a : LocallyConstant D.left M'.V => a x) hc
    _ = t.coefficient (r' x) :=
      congrArg (fun a : LocallyConstant D.left M.V => t.coefficient (a x)) he
    _ = _ := congrArg (fun a : LocallyConstant D.left M.V => t.coefficient (a x)) hs

end Langlands.Cohomology.ArtinComparison
