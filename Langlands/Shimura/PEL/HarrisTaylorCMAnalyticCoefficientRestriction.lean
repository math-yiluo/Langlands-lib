import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticEtaleLevels
import Langlands.Shimura.PEL.HarrisTaylorCMAnalyticCoefficients
import Langlands.Geometry.Analytic.SchemeAnalytificationEtaleBaseChange
import Langlands.Geometry.EtaleInverseImageSquareLaws
import Langlands.Geometry.EtaleRestrictionSheafCompose

/-! # Étale restriction of the analytic CM coefficient systems -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open Langlands.Analytic.SchemeAnalytification
open Langlands.Analytic.SaturatedAtlasPresentation
open Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtalePullback
open Langlands.Sheaf (moduleSheafUniverseLift)

section HorizontalPasting

variable {C₀ C₁ C₂ D₀ D₁ D₂ : Type*}
  [Category* C₀] [Category* C₁] [Category* C₂] [Category* D₀] [Category* D₁] [Category* D₂]
  {F : C₀ ⥤ C₁} {G : C₁ ⥤ C₂} {F' : D₀ ⥤ D₁} {G' : D₁ ⥤ D₂}
  {L L' : C₀ ⥤ D₀} {M M' : C₁ ⥤ D₁} {N N' : C₂ ⥤ D₂}

private theorem whisker_hComp
    (w : TwoSquare F L M F') (w' : TwoSquare G M N G')
    (v : TwoSquare F L' M' F') (v' : TwoSquare G M' N' G')
    (l : L ⟶ L') (m : M ⟶ M') (n : N ⟶ N')
    (h : w.whiskerLeft l = v.whiskerRight m)
    (h' : w'.whiskerLeft m = v'.whiskerRight n) :
    (w.hComp w').whiskerLeft l = (v.hComp v').whiskerRight n := by
  apply NatTrans.ext
  funext x
  have a := congrArg (fun t => NatTrans.app t x) h
  have b := congrArg (fun t => NatTrans.app t (F.obj x)) h'
  simp only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app] at a b
  simp only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.hComp_app,
    Functor.comp_obj, Functor.comp_map, Category.assoc]
  rw [← G'.map_comp, a, G'.map_comp, ← Category.assoc, b, Category.assoc]

private theorem hComp_vId (F : C₀ ⥤ C₁) (G : C₁ ⥤ C₂) :
    (TwoSquare.vId F).hComp (TwoSquare.vId G) = TwoSquare.vId (F ⋙ G) := by
  apply NatTrans.ext
  funext x
  simp only [TwoSquare.hComp_app, TwoSquare.vId_app, Functor.id_obj]
  exact (Category.id_comp _).trans (G.map_id _)

end HorizontalPasting

section CoefficientSquare

set_option quotPrecheck false

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (hSmall : StrongEtaleSmallIndexComparisonStatement.{0}) (R : Type) [CommRing R]

local notation "Sep" => (separatedLocallyFiniteTypeOver K).FullSubcategory
local notation "An" => localizedAnalytification K
local notation "M₀" => ModuleCat.{0} R
local notation "M₁" => ModuleCat.{1} R

local instance coefficientHasSheafify (X : Sep) :
    HasSheafify (etaleTopology ((An).obj X)) M₁ :=
  have := Langlands.Sheaf.Equivariant.Analytic.etaleSite_essentiallySmall_points.{0, 0, 0}
    ((An).obj X)
  moduleSiteHasSheafify _ R

local instance coefficientHasLeftKanExtension (X : Sep)
    (P : (SeparatedAlgebraicEtale K X)ᵒᵖ ⥤ M₁) :
    (separatedEtaleAnalytification K X hSmall).op.HasLeftKanExtension P :=
  moduleHasLeftKanExtensions _ R P

local notation "C[" X "," p "]" =>
  analyticCoefficientPullback K X p hSmall R
local notation "Lift[" X "]" => moduleSheafUniverseLift (Scheme.smallEtaleTopology (X).obj.left) R
local notation "Ana[" X "]" => analyticEtaleSheaf K X hSmall M₁

private def coefficientSquare {X Y : Sep} {X₀ Y₀ : Scheme.{0}}
    (p : X.obj.left ⟶ X₀) (q : Y.obj.left ⟶ Y₀)
    (i : Y₀ ⟶ X₀) [Etale i] (d : Y ⟶ X) (hd : Etale d.hom.left)
    (h : d.hom.left ≫ p = q ≫ i) :
    C[X,p] ⋙ analytifiedEtaleRestriction K d hd hSmall M₁ ≅ restriction i M₀ ⋙ C[Y,q] := by
  let : Etale d.hom.left := hd
  let algebraic := inverseImageRestrictionSquare R p i d.hom.left q h
  let lift := restrictionSheafComposeIso (ModuleCat.uliftFunctor.{1, 0} R) d.hom.left
  let analytic := analyticEtaleSheafRestrictionIso K d hd hSmall M₁
  let t := TwoSquare.hComp algebraic.hom (TwoSquare.hComp lift.hom analytic.hom)
  have : IsIso t := by
    dsimp only [t, TwoSquare.hComp]
    infer_instance
  exact asIso t

private theorem coefficientSquare_id {X : Sep} {S : Scheme.{0}} (p : X.obj.left ⟶ S)
    {i : S ⟶ S} [Etale i] {d : X ⟶ X} (hd : Etale d.hom.left)
    (h : d.hom.left ≫ p = p ≫ i) (ei : i = 𝟙 S) (ed : d = 𝟙 X)
    (P : Sheaf S.smallEtaleTopology M₀) :
    (coefficientSquare K hSmall R p p i d hd h).hom.app P ≫
        C[X,p].map ((restrictionCongr R ei ≪≫ restrictionId M₀).hom.app P) =
      (analytifiedEtaleRestrictionCongr K hSmall M₁ hd (show Etale (𝟙 X : X ⟶ X).hom.left by
          change Etale (𝟙 X.obj.left)
          infer_instance) ed ≪≫ analytifiedEtaleRestrictionId K hSmall M₁ X).hom.app
        (C[X,p].obj P) := by
  subst i
  subst d
  simp only [restrictionCongr, analytifiedEtaleRestrictionCongr, Iso.refl_trans]
  let L := (restrictionId (X := S) M₀).hom
  let M := (restrictionId (X := X.obj.left) M₀).hom
  let N := (restrictionId (X := X.obj.left) M₁).hom
  let O := (analytifiedEtaleRestrictionId K hSmall M₁ X).hom
  let a := (inverseImageRestrictionSquare R p (𝟙 S) (𝟙 X.obj.left) p h).hom
  let b := (restrictionSheafComposeIso (ModuleCat.uliftFunctor.{1, 0} R) (𝟙 X.obj.left)).hom
  let c := (analyticEtaleSheafRestrictionIso K (𝟙 X) hd hSmall M₁).hom
  have ha : TwoSquare.whiskerLeft a L = (TwoSquare.vId (inverseImage p R)).whiskerRight M := by
    apply NatTrans.ext
    funext Q
    simpa only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.vId_app,
      Functor.id_obj, Functor.comp_obj, Category.comp_id] using inverseImageRestrictionSquare_id R p h Q
  have hb : TwoSquare.whiskerLeft b M = (TwoSquare.vId Lift[X]).whiskerRight N := by
    apply NatTrans.ext
    funext Q
    simpa only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.vId_app,
      Functor.id_obj, Functor.comp_obj, Category.comp_id, moduleSheafUniverseLift, b, M, N] using
      restrictionSheafComposeIso_id (ModuleCat.uliftFunctor.{1, 0} R) Q
  have hc : TwoSquare.whiskerLeft c N = (TwoSquare.vId Ana[X]).whiskerRight O := by
    apply NatTrans.ext
    funext Q
    simpa only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.vId_app,
      Functor.id_obj, Functor.comp_obj, Category.comp_id] using
      analyticEtaleSheafRestriction_id K hSmall M₁ Q
  have hbc := whisker_hComp b c _ _ M N O hb hc
  have habc := whisker_hComp a (TwoSquare.hComp b c) _ _ L M O ha hbc
  have vabc : (TwoSquare.vId (inverseImage p R)).hComp
      ((TwoSquare.vId Lift[X]).hComp (TwoSquare.vId Ana[X])) = TwoSquare.vId C[X,p] :=
    (congrArg (TwoSquare.hComp (TwoSquare.vId (inverseImage p R))) (hComp_vId Lift[X] Ana[X])).trans
      (hComp_vId (inverseImage p R) (Lift[X] ⋙ Ana[X]))
  have hP := congrArg (fun t => NatTrans.app t P)
    (habc.trans (congrArg (fun t => TwoSquare.whiskerRight t O) vabc))
  change (TwoSquare.whiskerLeft (TwoSquare.hComp a (TwoSquare.hComp b c)) L).app P =
    O.app ((C[X,p]).obj P)
  exact hP.trans (Category.comp_id _)

set_option maxRecDepth 1600 in
private theorem coefficientSquare_comp {X Y Z : Sep} {S T U : Scheme.{0}}
    (p : X.obj.left ⟶ S) (q : Y.obj.left ⟶ T) (r : Z.obj.left ⟶ U)
    (i : T ⟶ S) [Etale i] (i' : U ⟶ T) [Etale i']
    (d : Y ⟶ X) (hd : Etale d.hom.left) (d' : Z ⟶ Y) (hd' : Etale d'.hom.left)
    {i₀ : U ⟶ S} [Etale i₀] {d₀ : Z ⟶ X} (hd₀ : Etale d₀.hom.left)
    (h : d.hom.left ≫ p = q ≫ i) (h' : d'.hom.left ≫ q = r ≫ i')
    (h₀ : d₀.hom.left ≫ p = r ≫ i₀) (ei : i₀ = i' ≫ i) (ed : d₀ = d' ≫ d)
    (P : Sheaf S.smallEtaleTopology M₀) :
    ((analytifiedEtaleRestriction K d' hd' hSmall M₁).map
        ((coefficientSquare K hSmall R p q i d hd h).hom.app P) ≫
      (coefficientSquare K hSmall R q r i' d' hd' h').hom.app ((restriction i M₀).obj P)) ≫
      C[Z,r].map ((restrictionComp i M₀ i' ≪≫ restrictionCongr R ei.symm).hom.app P) =
    (analytifiedEtaleRestrictionComp K d hd hSmall M₁ d' hd' ≪≫
      analytifiedEtaleRestrictionCongr K hSmall M₁ (show Etale (d' ≫ d).hom.left by
        change Etale (d'.hom.left ≫ d.hom.left)
        let : Etale d.hom.left := hd
        let : Etale d'.hom.left := hd'
        infer_instance) hd₀ ed.symm).hom.app (C[X,p].obj P) ≫
      (coefficientSquare K hSmall R p r i₀ d₀ hd₀ h₀).hom.app P := by
  subst i₀
  subst d₀
  simp only [restrictionCongr, analytifiedEtaleRestrictionCongr, Iso.trans_refl]
  let : Etale d.hom.left := hd
  let : Etale d'.hom.left := hd'
  let L := (restrictionComp i M₀ i').hom
  let M := (restrictionComp d.hom.left M₀ d'.hom.left).hom
  let N := (restrictionComp d.hom.left M₁ d'.hom.left).hom
  let O := (analytifiedEtaleRestrictionComp K d hd hSmall M₁ d' hd').hom
  let a := (inverseImageRestrictionSquare R p i d.hom.left q h).hom
  let a' := (inverseImageRestrictionSquare R q i' d'.hom.left r h').hom
  let a₀ := (inverseImageRestrictionSquare R p (i' ≫ i) (d'.hom.left ≫ d.hom.left) r h₀).hom
  let b := (restrictionSheafComposeIso (ModuleCat.uliftFunctor.{1, 0} R) d.hom.left).hom
  let b' := (restrictionSheafComposeIso (ModuleCat.uliftFunctor.{1, 0} R) d'.hom.left).hom
  let b₀ := (restrictionSheafComposeIso (ModuleCat.uliftFunctor.{1, 0} R)
    (d'.hom.left ≫ d.hom.left)).hom
  let c := (analyticEtaleSheafRestrictionIso K d hd hSmall M₁).hom
  let c' := (analyticEtaleSheafRestrictionIso K d' hd' hSmall M₁).hom
  let c₀ := (analyticEtaleSheafRestrictionIso K (d' ≫ d) hd₀ hSmall M₁).hom
  have ha : (TwoSquare.vComp a a').whiskerLeft L = TwoSquare.whiskerRight a₀ M := by
    apply NatTrans.ext
    funext Q
    simpa only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.vComp_app,
      Functor.comp_obj, Category.assoc] using
      inverseImageRestrictionSquare_comp R p i d.hom.left q h i' d'.hom.left r h' h₀ Q
  have hb : (TwoSquare.vComp b b').whiskerLeft M = TwoSquare.whiskerRight b₀ N := by
    apply NatTrans.ext
    funext Q
    simpa only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.vComp_app,
      Functor.comp_obj, Category.assoc, b, b', b₀, M, N] using
      restrictionSheafComposeIso_comp (ModuleCat.uliftFunctor.{1, 0} R) d.hom.left d'.hom.left Q
  have hc : (TwoSquare.vComp c c').whiskerLeft N = TwoSquare.whiskerRight c₀ O := by
    apply NatTrans.ext
    funext Q
    simpa only [TwoSquare.whiskerLeft_app, TwoSquare.whiskerRight_app, TwoSquare.vComp_app,
      Functor.comp_obj, Category.assoc] using (analyticEtaleSheafRestriction_comp K d hd
        hSmall M₁ d' hd' Q).symm
  have hbc := whisker_hComp _ _ _ _ M N O hb hc
  have habc := whisker_hComp (TwoSquare.vComp a a') _ _ _ L M O ha hbc
  have paste := (TwoSquare.hCompVCompHComp a (TwoSquare.hComp b c) a' (TwoSquare.hComp b' c')).trans
    (congrArg (TwoSquare.hComp (TwoSquare.vComp a a')) (TwoSquare.hCompVCompHComp b c b' c'))
  have total := (congrArg (fun t => TwoSquare.whiskerLeft t L) paste).trans habc
  change (TwoSquare.whiskerLeft
      (TwoSquare.vComp (TwoSquare.hComp a (TwoSquare.hComp b c))
        (TwoSquare.hComp a' (TwoSquare.hComp b' c'))) L).app P =
    (TwoSquare.whiskerRight (TwoSquare.hComp a₀ (TwoSquare.hComp b₀ c₀)) O).app P
  exact congrArg (fun t => NatTrans.app t P) total

end CoefficientSquare

open NumberField _root_.Algebra Langlands.AbelianScheme HarrisPolarizedWeilLevel
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.GroupScheme

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  (preservation : pullbackTensorComparisonIsIsoStatement.{0})
  (composition : PullbackTensorCompositionStatement.{0})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{0})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{0})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{0})
  (symmetry : PullbackTensorSymmetryStatement.{0})
  (stability : PicardZeroPullbackStatement.{0})
  (square : MumfordBundlePicardZeroStatement.{0})
  (universality : PicardZeroUniversalBaseChangeStatement.{0})
  (dualityNaturality : DualAbelianBaseChangeNaturalityStatement.{0})
  (polarizationStability : PolarizationBaseChangeStatement.{0})
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (h : Global.RationalProfiniteIntegerAdeleComparison)
  (htor : TorsionFiniteEtaleStatement.{0})

open Langlands.AlgebraicGeometry

variable (q : CMRepresentabilityStatement D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor)
  (kLocal : Type) [NontriviallyNormedField kLocal] [IsUltrametricDist kLocal]
  [CompleteSpace kLocal] [Algebra F kLocal]

variable {V U : SmallCMLevel D} (k : V ⟶ U) (hSmall : StrongEtaleSmallIndexComparisonStatement.{0})

local notation "original" => cmSchemeTower D C preservation composition unitCoherence
  associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q
local notation "fieldProjection" => cmFieldProjection D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal
local notation "fieldSeparated" => cmFieldSeparatedTower D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal

variable (R : Type) [CommRing R]

local notation "pullCoefficient" => cmFieldAnalyticCoefficientPullback D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal

local notation "fieldEtale" => cmFieldSchemeTower_map_etale D C preservation composition
  unitCoherence associativity comparison symmetry stability square universality dualityNaturality
  polarizationStability compatibility h htor q kLocal

set_option maxHeartbeats 1200000 in
/-- On an étale arrow of the represented tower, first restricting the original algebraic
coefficient sheaf or first taking its actual analytic inverse image gives naturally
isomorphic sheaves on the source analytic level. -/
def cmFieldAnalyticCoefficientRestrictionIso (hk : Etale ((original).map k)) :
    letI : Etale ((original).map k) := hk
    let d := (fieldSeparated).map k
    let hEt := cmFieldSchemeTower_map_etale D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q kLocal k hk
    pullCoefficient U hSmall R ⋙ analytifiedEtaleRestriction kLocal d hEt hSmall (ModuleCat.{1} R) ≅
      restriction ((original).map k) (ModuleCat.{0} R) ⋙ pullCoefficient V hSmall R := by
  let X := (fieldSeparated).obj U
  let Y := (fieldSeparated).obj V
  let S := (original).obj U
  let T := (original).obj V
  let p : X.obj.left ⟶ S := (fieldProjection).app U
  let s : Y.obj.left ⟶ T := (fieldProjection).app V
  let i : T ⟶ S := (original).map k
  let d : Y ⟶ X := (fieldSeparated).map k
  letI : Etale i := hk
  let hEt : Etale d.hom.left := cmFieldSchemeTower_map_etale D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q kLocal k hk
  have hComm : d.hom.left ≫ p = s ≫ i := (fieldProjection).naturality k
  exact coefficientSquare kLocal hSmall R (X := X) (Y := Y) (X₀ := S) (Y₀ := T) p s i d hEt hComm

local notation "coefficientComparison" => cmFieldAnalyticCoefficientRestrictionIso D C
  preservation composition unitCoherence associativity comparison symmetry stability square
  universality dualityNaturality polarizationStability compatibility h htor q kLocal

set_option quotPrecheck false in
local notation "M₀" => ModuleCat.{0} R
set_option quotPrecheck false in
local notation "M₁" => ModuleCat.{1} R

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 1600 in
/-- The comparison on a represented arrow whose scheme maps are identities agrees with the identity
restrictions of the original and analytified coefficient sheaves. -/
theorem cmFieldAnalyticCoefficientRestrictionIso_id_of_eq (a : U ⟶ U)
    (hk : Etale ((original).map a))
    (ei : (original).map a = 𝟙 _) (ed : (fieldSeparated).map a = 𝟙 _)
    (P : Sheaf ((original).obj U).smallEtaleTopology M₀) :
    let : Etale ((original).map a) := hk
    let X : (separatedLocallyFiniteTypeOver kLocal).FullSubcategory := (fieldSeparated).obj U
    let hEt := fieldEtale a hk
    (coefficientComparison a hSmall R hk).hom.app P ≫
        (pullCoefficient U hSmall R).map
          ((restrictionCongr R ei ≪≫ restrictionId M₀).hom.app P) =
      (analytifiedEtaleRestrictionCongr kLocal hSmall M₁ hEt
          (show Etale (𝟙 X : X ⟶ X).hom.left by
            change Etale (𝟙 X.obj.left)
            infer_instance) ed ≪≫
        analytifiedEtaleRestrictionId kLocal hSmall M₁ X).hom.app
          ((pullCoefficient U hSmall R).obj P) := by
  let X := (fieldSeparated).obj U
  let S := (original).obj U
  let p : X.obj.left ⟶ S := (fieldProjection).app U
  let i : S ⟶ S := (original).map a
  let d : X ⟶ X := (fieldSeparated).map a
  let : Etale i := hk
  let hEt : Etale d.hom.left := fieldEtale a hk
  have hComm : d.hom.left ≫ p = p ≫ i := (fieldProjection).naturality a
  exact coefficientSquare_id kLocal hSmall R (X := X) (S := S) p
    (i := i) (d := d) hEt hComm ei ed P

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 1600 in
/-- The comparison on a represented identity arrow agrees with the identity
restrictions of the original and analytified coefficient sheaves. -/
theorem cmFieldAnalyticCoefficientRestrictionIso_id
    (hk : Etale ((original).map (𝟙 U)))
    (P : Sheaf ((original).obj U).smallEtaleTopology M₀) :
    let : Etale ((original).map (𝟙 U)) := hk
    let X : (separatedLocallyFiniteTypeOver kLocal).FullSubcategory := (fieldSeparated).obj U
    let hEt := fieldEtale (𝟙 U) hk
    (coefficientComparison (𝟙 U) hSmall R hk).hom.app P ≫
        (pullCoefficient U hSmall R).map
          ((restrictionCongr R ((original).map_id U) ≪≫ restrictionId M₀).hom.app P) =
      (analytifiedEtaleRestrictionCongr kLocal hSmall M₁ hEt
          (show Etale (𝟙 X : X ⟶ X).hom.left by
            change Etale (𝟙 X.obj.left)
            infer_instance) ((fieldSeparated).map_id U) ≪≫
        analytifiedEtaleRestrictionId kLocal hSmall M₁ X).hom.app
          ((pullCoefficient U hSmall R).obj P) :=
  cmFieldAnalyticCoefficientRestrictionIso_id_of_eq D C preservation composition unitCoherence
    associativity comparison symmetry stability square universality dualityNaturality
    polarizationStability compatibility h htor q kLocal hSmall R (𝟙 U) hk
    ((original).map_id U) ((fieldSeparated).map_id U) P

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 2000 in
/-- The comparisons on successive represented étale arrows paste to the comparison
on their composite under the canonical restriction isomorphisms. -/
theorem cmFieldAnalyticCoefficientRestrictionIso_comp {W : SmallCMLevel D}
    (l : W ⟶ V) (hk : Etale ((original).map k)) (hl : Etale ((original).map l))
    (hkl : Etale ((original).map (l ≫ k)))
    (P : Sheaf ((original).obj U).smallEtaleTopology M₀) :
    let : Etale ((original).map k) := hk
    let : Etale ((original).map l) := hl
    let : Etale ((original).map (l ≫ k)) := hkl
    let d := (fieldSeparated).map k
    let e := (fieldSeparated).map l
    let hd := fieldEtale k hk
    let he := fieldEtale l hl
    let hde := fieldEtale (l ≫ k) hkl
    ((analytifiedEtaleRestriction kLocal e he hSmall M₁).map
        ((coefficientComparison k hSmall R hk).hom.app P) ≫
      (coefficientComparison l hSmall R hl).hom.app ((restriction ((original).map k) M₀).obj P)) ≫
      (pullCoefficient W hSmall R).map
        ((restrictionComp ((original).map k) M₀ ((original).map l) ≪≫
          restrictionCongr R ((original).map_comp l k).symm).hom.app P) =
    (analytifiedEtaleRestrictionComp kLocal d hd hSmall M₁ e he ≪≫
      analytifiedEtaleRestrictionCongr kLocal hSmall M₁ (show Etale (e ≫ d).hom.left by
          change Etale (e.hom.left ≫ d.hom.left)
          let : Etale d.hom.left := hd
          let : Etale e.hom.left := he
          infer_instance) hde ((fieldSeparated).map_comp l k).symm).hom.app
        ((pullCoefficient U hSmall R).obj P) ≫
      (coefficientComparison (l ≫ k) hSmall R hkl).hom.app P := by
  let X := (fieldSeparated).obj U
  let Y := (fieldSeparated).obj V
  let Z := (fieldSeparated).obj W
  let S := (original).obj U
  let T := (original).obj V
  let U₀ := (original).obj W
  let p : X.obj.left ⟶ S := (fieldProjection).app U
  let s : Y.obj.left ⟶ T := (fieldProjection).app V
  let t : Z.obj.left ⟶ U₀ := (fieldProjection).app W
  let i : T ⟶ S := (original).map k
  let j : U₀ ⟶ T := (original).map l
  let ij : U₀ ⟶ S := (original).map (l ≫ k)
  let d : Y ⟶ X := (fieldSeparated).map k
  let e : Z ⟶ Y := (fieldSeparated).map l
  let de : Z ⟶ X := (fieldSeparated).map (l ≫ k)
  let : Etale i := hk
  let : Etale j := hl
  let : Etale ij := hkl
  let hd : Etale d.hom.left := fieldEtale k hk
  let he : Etale e.hom.left := fieldEtale l hl
  let hde : Etale de.hom.left := fieldEtale (l ≫ k) hkl
  have hComm : d.hom.left ≫ p = s ≫ i := (fieldProjection).naturality k
  have hComm' : e.hom.left ≫ s = t ≫ j := (fieldProjection).naturality l
  have hComm₀ : de.hom.left ≫ p = t ≫ ij := (fieldProjection).naturality (l ≫ k)
  have eij : ij = j ≫ i := (original).map_comp l k
  have ede : de = e ≫ d := (fieldSeparated).map_comp l k
  exact coefficientSquare_comp kLocal hSmall R (X := X) (Y := Y) (Z := Z)
    (S := S) (T := T) (U := U₀) p s t i j d hd e he (i₀ := ij) (d₀ := de)
    hde hComm hComm' hComm₀ eij ede P

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
