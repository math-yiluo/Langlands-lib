import Langlands.Shimura.PEL.HarrisKottwitzTameRefinementClasses
import Langlands.AlgebraicGeometry.LocallyNoetherianComponentCoproduct
import Langlands.AnthropicFLT.P2M.Sol.S_AlgebraicGeometry_IsZariskiLocalAtTarget_sigmaMap
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! # Relative representability of the integral tame level maps -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open PrimeLocalBases (component componentHomTo)
open Langlands.AlgebraicGeometry
  (componentDesc componentι componentι_componentDesc component_hom_ext componentMap
    componentMap_comp componentHomTo_ι componentCoproductIso componentCoproductIso_ι)
open P2MW.S_AlgebraicGeometry_IsZariskiLocalAtTarget_sigmaMap.AlgebraicGeometry.SigmaMapU4
  (isPullback_sigmaι_sigmaMap)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U W : TameLevel D p} {S Y : PrimeLocalBases K p}

local notation "tower" => WithAwayLevel.classTowerPresheaf Dat P hAway compatibility
local notation "Class" B:arg V:arg =>
  Functor.obj (integralLevelFunctor Dat P hAway compatibility V) (op B)

section Components

variable (f : U ⟶ W)
    (x : ∀ d : _root_.ConnectedComponents S.obj.left,
      WithAwayLevel (Dat := Dat) (P := P) (s := (component S d).obj.hom) hAway compatibility W)

private def coarseClass : Class S W :=
  fun d => Quotient.mk _ (x d)

private def componentCover (d : _root_.ConnectedComponents S.obj.left) :
    TameRefinementCover (x d).level f :=
  TameRefinementCover.ofLevel _ _

private abbrev coverScheme (d : _root_.ConnectedComponents S.obj.left) : Scheme.{0} :=
  (componentCover f x d).cover.obj.left

private abbrev coverProjection (d : _root_.ConnectedComponents S.obj.left) :
    coverScheme f x d ⟶ (component S d).obj.left :=
  (componentCover f x d).cover.obj.hom

private def refinementProjection : (∐ coverScheme f x) ⟶ S.obj.left :=
  Limits.Sigma.map (coverProjection f x) ≫ (componentCoproductIso S.obj.left).hom

private theorem componentProjection_pullback (d : _root_.ConnectedComponents S.obj.left) :
    IsPullback (Sigma.ι (coverScheme f x) d) (coverProjection f x d)
      (refinementProjection f x) (componentι S.obj.left d) := by
  have hs := (isPullback_sigmaι_sigmaMap (coverProjection f x) d).flip
  have ht : IsPullback (Sigma.ι (fun d => (component S d).obj.left) d) (𝟙 _)
      (componentCoproductIso S.obj.left).hom (componentι S.obj.left d) :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  simpa only [refinementProjection, Category.comp_id] using hs.paste_vert ht

private theorem refinementProjection_finiteEtale :
    IsFinite (refinementProjection f x) ∧ Etale (refinementProjection f x) := by
  let F := P2MW.S_AlgebraicGeometry_IsZariskiLocalAtTarget_sigmaMap.solution
  have : IsFinite (Limits.Sigma.map (coverProjection f x)) :=
    F @IsFinite _ (fun d => (componentCover f x d).cover.property.1)
  have : Etale (Limits.Sigma.map (coverProjection f x)) :=
    F @Etale _ (fun d => (componentCover f x d).cover.property.2)
  unfold refinementProjection
  exact ⟨inferInstance, inferInstance⟩

private def refinementBase : PrimeLocalBases K p :=
  letI : IsFinite (refinementProjection f x) := (refinementProjection_finiteEtale f x).1
  ⟨Over.mk (refinementProjection f x ≫ S.obj.hom),
    LocallyOfFiniteType.isLocallyNoetherian (refinementProjection f x)⟩

private def projection : refinementBase f x ⟶ S :=
  ObjectProperty.homMk (Over.homMk (refinementProjection f x) rfl)

variable (b : Y ⟶ S)

private def componentLift (c : _root_.ConnectedComponents Y.obj.left)
    (d : _root_.ConnectedComponents S.obj.left) (hd : componentMap b.hom.left c = d)
    (k : Over.mk b.hom.left ⟶ Over.mk (refinementProjection f x)) :
    Over.mk (componentHomTo b c d hd).hom.left ⟶ (componentCover f x d).cover.obj :=
  let square := componentProjection_pullback f x d
  let kc := componentι Y.obj.left c ≫ k.left
  let bc := (componentHomTo b c d hd).hom.left
  have h : kc ≫ refinementProjection f x = bc ≫ componentι S.obj.left d := by
    have hk : k.left ≫ refinementProjection f x = b.hom.left := Over.w k
    change (componentι Y.obj.left c ≫ k.left) ≫ refinementProjection f x = _
    rw [Category.assoc, hk]
    exact (componentHomTo_ι b.hom.left c d hd).symm
  Over.homMk (square.lift kc bc h) (square.lift_snd _ _ h)

@[reassoc]
private theorem componentLift_ι (c : _root_.ConnectedComponents Y.obj.left)
    (d : _root_.ConnectedComponents S.obj.left) (hd : componentMap b.hom.left c = d)
    (k : Over.mk b.hom.left ⟶ Over.mk (refinementProjection f x)) :
    (componentLift f x b c d hd k).left ≫ Sigma.ι (coverScheme f x) d =
      componentι Y.obj.left c ≫ k.left :=
  (componentProjection_pullback f x d).lift_fst _ _ _

private def refinementClass (k : Over.mk b.hom.left ⟶ Over.mk (refinementProjection f x)) :
    Class Y U :=
  fun c =>
    let d := componentMap b.hom.left c
    let bc := componentHomTo b c d rfl
    Quotient.mk _ ((componentCover f x d).homTuple bc.hom.left (Over.w bc.hom)
      (componentLift f x b c d rfl k))

private theorem refinementClass_translate (k : Over.mk b.hom.left ⟶
    Over.mk (refinementProjection f x)) :
    ((tower).obj (op Y)).map f (refinementClass f x b k) =
      ((tower).map b.op).app W (coarseClass x) := by
  funext c
  let d := componentMap b.hom.left c
  let bc := componentHomTo b c d rfl
  let R := componentCover f x d
  let kc := componentLift f x b c d rfl k
  exact congrArg (Quotient.mk _) (R.homTuple_translate bc.hom.left (Over.w bc.hom) kc)

private theorem refinementClass_injective (hW : TameLevelSufficientlySmall D p W) :
    Function.Injective (refinementClass f x b) := by
  intro k l he
  apply Over.OverMorphism.ext
  apply component_hom_ext Y.obj.left
  intro c
  let d := componentMap b.hom.left c
  let bc := componentHomTo b c d rfl
  have hc : componentLift f x b c d rfl k = componentLift f x b c d rfl l :=
    ((componentCover f x d).connectedTestClassEquiv bc hW).injective
      (Subtype.ext (congrFun he c))
  rw [← componentLift_ι f x b c d rfl k, ← componentLift_ι f x b c d rfl l, hc]

private theorem exists_refinementClass_eq (hW : TameLevelSufficientlySmall D p W)
    (u : Class Y U)
    (hu : ((tower).obj (op Y)).map f u = ((tower).map b.op).app W (coarseClass x)) :
    ∃ k : Over.mk b.hom.left ⟶ Over.mk (refinementProjection f x),
      refinementClass f x b k = u := by
  let d (c : _root_.ConnectedComponents Y.obj.left) := componentMap b.hom.left c
  let bc (c : _root_.ConnectedComponents Y.obj.left) := componentHomTo b c (d c) rfl
  let eqv (c : _root_.ConnectedComponents Y.obj.left) :=
    (componentCover f x (d c)).connectedTestClassEquiv (bc c) hW
  have hcoarse (c : _root_.ConnectedComponents Y.obj.left) :
      ((WithAwayLevel.connectedClassTower (Dat := Dat) (P := P) (s := (component Y c).obj.hom)
        (hAway := hAway) (compatibility := compatibility)).map f) (u c) =
        Quotient.mk _ ((x (d c)).pullbackOver (bc c).hom.left (Over.w (bc c).hom)) :=
    congrFun hu c
  let k (c : _root_.ConnectedComponents Y.obj.left) := (eqv c).symm ⟨u c, hcoarse c⟩
  let l := componentDesc Y.obj.left (fun c => (k c).left ≫ Sigma.ι (coverScheme f x) (d c))
  have hl : l ≫ refinementProjection f x = b.hom.left := by
    apply component_hom_ext Y.obj.left
    intro c
    rw [← Category.assoc, componentι_componentDesc, Category.assoc,
      (componentProjection_pullback f x (d c)).w, ← Category.assoc, Over.w (k c)]
    exact componentHomTo_ι b.hom.left c (d c) rfl
  refine ⟨Over.homMk l hl, ?_⟩
  funext c
  have hc : componentLift f x b c (d c) rfl (Over.homMk l hl) = k c := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (Sigma.ι (coverScheme f x) (d c))).mp
    rw [componentLift_ι]
    exact componentι_componentDesc _ _ c
  change ((eqv c) (componentLift f x b c (d c) rfl (Over.homMk l hl))).val = u c
  rw [hc]
  exact congrArg Subtype.val ((eqv c).apply_symm_apply ⟨u c, hcoarse c⟩)

private theorem refinementClass_component (c : _root_.ConnectedComponents Y.obj.left)
    (d : _root_.ConnectedComponents S.obj.left) (hd : componentMap b.hom.left c = d)
    (k : Over.mk b.hom.left ⟶ Over.mk (refinementProjection f x)) :
    let bc := componentHomTo b c d hd
    refinementClass f x b k c =
      Quotient.mk _ ((componentCover f x d).homTuple bc.hom.left (Over.w bc.hom)
        (componentLift f x b c d hd k)) := by
  subst d
  rfl

private theorem componentClass_congr
    (d : _root_.ConnectedComponents S.obj.left)
    {T : PrimeLocalBases K p} [ConnectedSpace T.obj.left]
    {g g' : T ⟶ component S d} (e : g = g')
    {k : Over.mk g.hom.left ⟶ (componentCover f x d).cover.obj}
    {k' : Over.mk g'.hom.left ⟶ (componentCover f x d).cover.obj}
    (hk : k.left = k'.left) :
    Quotient.mk (WithAwayLevel.setoid (Dat := Dat) (P := P) (s := T.obj.hom)
      (hAway := hAway) (compatibility := compatibility) U)
      ((componentCover f x d).homTuple g.hom.left (Over.w g.hom) k) =
      Quotient.mk _ ((componentCover f x d).homTuple g'.hom.left (Over.w g'.hom) k') := by
  subst g'
  rw [show k = k' from Over.OverMorphism.ext hk]

private def testLift (k : Y ⟶ refinementBase f x) (hk : k ≫ projection f x = b) :
    Over.mk b.hom.left ⟶ Over.mk (refinementProjection f x) :=
  Over.homMk k.hom.left (congrArg (fun q : Y ⟶ S => q.hom.left) hk)

private def universalRefinement : Class (refinementBase f x) U :=
  refinementClass f x (projection f x) (𝟙 _)

private theorem universalRefinement_pullback (k : Y ⟶ refinementBase f x)
    (hk : k ≫ projection f x = b) :
    ((tower).map k.op).app U (universalRefinement f x) =
      refinementClass f x b (testLift f x b k hk) := by
  subst b
  funext c
  let Z := refinementBase f x
  let π := projection f x
  let e := componentMap k.hom.left c
  let d := componentMap π.hom.left e
  let kc := componentHomTo k c e rfl
  let πe := componentHomTo π e d rfl
  let R := componentCover f x d
  have hd : componentMap (k ≫ π).hom.left c = d := componentMap_comp k.hom.left π.hom.left c
  let bc := componentHomTo (k ≫ π) c d hd
  have he : kc ≫ πe = bc := PrimeLocalBases.componentHomTo_comp π k c e d rfl rfl
  let m := componentLift f x π e d rfl (𝟙 _)
  let n := R.compLift πe.hom.left kc.hom.left m
  let l := componentLift f x (k ≫ π) c d hd (testLift f x (k ≫ π) k rfl)
  have hι : n.left = l.left := by
    apply (cancel_mono (Sigma.ι (coverScheme f x) d)).mp
    change (kc.hom.left ≫ m.left) ≫ Sigma.ι (coverScheme f x) d = l.left ≫ _
    have hm : m.left ≫ Sigma.ι (coverScheme f x) d = componentι Z.obj.left e := by
      calc
        _ = componentι Z.obj.left e ≫ 𝟙 _ := componentLift_ι f x π e d rfl (𝟙 _)
        _ = _ := Category.comp_id _
    have hl : l.left ≫ Sigma.ι (coverScheme f x) d = componentι Y.obj.left c ≫ k.hom.left :=
      componentLift_ι f x (k ≫ π) c d hd (testLift f x (k ≫ π) k rfl)
    rw [Category.assoc, hm, hl]
    exact componentHomTo_ι k.hom.left c e rfl
  change (WithAwayLevel.classTowerPullback Dat P hAway compatibility k).app U
    (universalRefinement f x) c = _
  rw [WithAwayLevel.classTowerPullback_app_eq Dat P hAway compatibility k U _ c e rfl]
  rw [refinementClass_component f x (k ≫ π) c d hd]
  change Quotient.mk _ ((R.homTuple πe.hom.left (Over.w πe.hom) m).pullbackOver
      kc.hom.left (Over.w kc.hom)) = Quotient.mk _ (R.homTuple bc.hom.left (Over.w bc.hom) l)
  trans Quotient.mk _ (R.homTuple (kc ≫ πe).hom.left (Over.w (kc ≫ πe).hom) n)
  · exact Quotient.sound ⟨(R.homTupleCompIso πe.hom.left (Over.w πe.hom)
      kc.hom.left (Over.w kc.hom) m).symm⟩
  · exact componentClass_congr f x d he hι

private theorem refinement_isPullback (hW : TameLevelSufficientlySmall D p W) :
    IsPullback (uliftYonedaEquiv.{1}.symm (universalRefinement f x))
      (uliftYoneda.{1}.map (projection f x)) ((tower).flip.map f)
      (uliftYonedaEquiv.{1}.symm (coarseClass x)) := by
  apply IsPullback.of_forall_isPullback_app
  rintro ⟨Y⟩
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨k⟩
    change ((tower).obj (op Y)).map f (((tower).map k.op).app U (universalRefinement f x)) =
      ((tower).map (k ≫ projection f x).op).app W (coarseClass x)
    rw [universalRefinement_pullback f x (k ≫ projection f x) k rfl]
    exact refinementClass_translate f x _ _
  · rintro ⟨k⟩ ⟨l⟩ ⟨he, hbase⟩
    have hkl : k ≫ projection f x = l ≫ projection f x := congrArg ULift.down hbase
    change ((tower).map k.op).app U (universalRefinement f x) =
      ((tower).map l.op).app U (universalRefinement f x) at he
    rw [universalRefinement_pullback f x (l ≫ projection f x) k hkl,
      universalRefinement_pullback f x (l ≫ projection f x) l rfl] at he
    have h := refinementClass_injective f x (l ≫ projection f x) hW he
    apply congrArg ULift.up
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact congrArg (fun q => q.left) h
  · rintro u ⟨b⟩ hu
    change ((tower).obj (op Y)).map f u = ((tower).map b.op).app W (coarseClass x) at hu
    obtain ⟨k, hk⟩ := exists_refinementClass_eq f x b hW u hu
    let g : Y ⟶ refinementBase f x :=
      ObjectProperty.homMk (Over.homMk k.left (by
        have hw : k.left ≫ refinementProjection f x = b.hom.left := Over.w k
        change k.left ≫ (refinementProjection f x ≫ S.obj.hom) = Y.obj.hom
        rw [← Category.assoc, hw, Over.w b.hom]))
    have hg : g ≫ projection f x = b := by
      apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      exact Over.w k
    refine ⟨ULift.up g, ?_, congrArg ULift.up hg⟩
    change ((tower).map g.op).app U (universalRefinement f x) = u
    rw [universalRefinement_pullback f x b g hg]
    rw [show testLift f x b g hg = k from Over.OverMorphism.ext rfl]
    exact hk

end Components

/-- At sufficiently small coarse level the integral tame level map is relatively
representable by finite étale morphisms on the prime-local category of tests. -/
theorem integralLevelMapRelativelyFiniteEtale (f : U ⟶ W) (hW : TameLevelSufficientlySmall D p W) :
    (MorphismProperty.inverseImage ((@IsFinite ⊓ @Etale) : MorphismProperty Scheme.{0})
      ((ObjectProperty.ι _ : PrimeLocalBases K p ⥤ _) ⋙ Over.forget _)).relative
        uliftYoneda.{1} ((tower).flip.map f) := by
  apply MorphismProperty.relative.of_exists
  intro S g
  let v : Class S W := uliftYonedaEquiv.{1} g
  let x (d : _root_.ConnectedComponents S.obj.left) :
      WithAwayLevel (Dat := Dat) (P := P) (s := (component S d).obj.hom) hAway compatibility W :=
    Quotient.out (v d)
  have hx : coarseClass x = v := funext (fun d => Quotient.out_eq (v d))
  have hg : uliftYonedaEquiv.{1}.symm (coarseClass x) = g := by
    rw [hx, Equiv.symm_apply_apply]
  refine ⟨refinementBase f x, uliftYonedaEquiv.{1}.symm (universalRefinement f x),
    projection f x, ?_, refinementProjection_finiteEtale f x⟩
  rw [← hg]
  exact refinement_isPullback f x hW

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
