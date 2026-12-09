import Langlands.Shimura.PEL.HarrisKottwitzTameRefinementCover
import Langlands.Shimura.PEL.HarrisTaylorCMConjugationSchemes
import Langlands.AlgebraicGeometry.LocallyNoetherianComponentCoproduct

/-! # Finite étale level maps of integral Harris moduli schemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open PrimeLocalBases (component componentInclusion componentHomTo)
open Langlands.AlgebraicGeometry
  (componentDesc componentι componentι_componentDesc component_hom_ext componentMap
    componentMap_comp componentHomTo_ι componentHomTo_unique componentOpenCover)

section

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
    {U W : TameLevel D p} {S Y T : PrimeLocalBases K p}
    {f : U ⟶ W} {x : WithAwayLevel (Dat := Dat) (P := P) (s := S.obj.hom) hAway compatibility W}

local notation "tower" => WithAwayLevel.classTowerPresheaf Dat P hAway compatibility
local notation "Class" B:arg V:arg =>
  Functor.obj (integralLevelFunctor Dat P hAway compatibility V) (op B)

omit [IsTotallyComplex K] in
private theorem componentHomTo_comp_inclusion (g : T ⟶ Y)
    (c : _root_.ConnectedComponents T.obj.left) (d : _root_.ConnectedComponents Y.obj.left)
    (hd : componentMap g.hom.left c = d) :
    componentHomTo g c d hd ≫ componentInclusion Y d = componentInclusion T c ≫ g := by
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  exact componentHomTo_ι g.hom.left c d hd

variable (R : TameRefinementCover x.level f)

private def liftTuple (b : Y ⟶ S) (k : Over.mk b.hom.left ⟶ R.cover.obj) :
    WithAwayLevel (Dat := Dat) (P := P) (s := Y.obj.hom) hAway compatibility U :=
  R.homTuple b.hom.left (Over.w b.hom) k

private theorem liftTuple_congr {b b' : Y ⟶ S} (e : b = b')
    {k : Over.mk b.hom.left ⟶ R.cover.obj} {k' : Over.mk b'.hom.left ⟶ R.cover.obj}
    (hk : k.left = k'.left) : liftTuple R b k = liftTuple R b' k' := by
  subst b'
  rw [show k = k' from Over.OverMorphism.ext hk]

private def liftClass (b : Y ⟶ S) (k : Over.mk b.hom.left ⟶ R.cover.obj) : Class Y U :=
  fun c => Quotient.mk _ (liftTuple R (componentInclusion Y c ≫ b)
    (R.compLift b.hom.left (componentInclusion Y c).hom.left k))

private theorem liftClass_congr {b b' : Y ⟶ S} (e : b = b')
    {k : Over.mk b.hom.left ⟶ R.cover.obj} {k' : Over.mk b'.hom.left ⟶ R.cover.obj}
    (hk : k.left = k'.left) : liftClass R b k = liftClass R b' k' := by
  subst b'
  rw [show k = k' from Over.OverMorphism.ext hk]

private def coarseClass (b : Y ⟶ S)
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := S.obj.hom) hAway compatibility W) :
    Class Y W :=
  fun c => Quotient.mk _ (x.pullbackOver ((componentInclusion Y c ≫ b).hom.left)
    (Over.w (componentInclusion Y c ≫ b).hom))

private theorem liftClass_translate (b : Y ⟶ S) (k : Over.mk b.hom.left ⟶ R.cover.obj) :
    ((tower).obj (op Y)).map f (liftClass R b k) = coarseClass b x := by
  funext c
  change Quotient.mk _ ((liftTuple R _ _).translate f) =
    Quotient.mk _ (x.pullbackOver ((componentInclusion Y c ≫ b).hom.left)
      (Over.w (componentInclusion Y c ≫ b).hom))
  exact congrArg (Quotient.mk _) (R.homTuple_translate _ _ _)

private theorem liftClass_pullback (b : Y ⟶ S) (g : T ⟶ Y)
    (k : Over.mk b.hom.left ⟶ R.cover.obj) :
    ((tower).map g.op).app U (liftClass R b k) =
      liftClass R (g ≫ b) (R.compLift b.hom.left g.hom.left k) := by
  funext c
  let d := componentMap g.hom.left c
  let gd := componentHomTo g c d rfl
  let i := componentInclusion Y d
  let j := componentInclusion T c
  let k' := R.compLift b.hom.left i.hom.left k
  change (WithAwayLevel.classTowerPullback Dat P hAway compatibility g).app U
    (liftClass R b k) c = _
  rw [WithAwayLevel.classTowerPullback_app_eq Dat P hAway compatibility g U _ c d rfl]
  change Quotient.mk _ ((liftTuple R (i ≫ b) k').pullbackOver gd.hom.left (Over.w gd.hom)) =
    Quotient.mk _ (liftTuple R (j ≫ g ≫ b)
      (R.compLift (g ≫ b).hom.left j.hom.left (R.compLift b.hom.left g.hom.left k)))
  have he : gd ≫ i ≫ b = j ≫ g ≫ b := by
    rw [← Category.assoc gd i b, componentHomTo_comp_inclusion g c d rfl, Category.assoc]
  have hk : liftTuple R (gd ≫ i ≫ b) (R.compLift (i ≫ b).hom.left gd.hom.left k') =
      liftTuple R (j ≫ g ≫ b)
        (R.compLift (g ≫ b).hom.left j.hom.left (R.compLift b.hom.left g.hom.left k)) := by
    apply liftTuple_congr R he
    change gd.hom.left ≫ i.hom.left ≫ k.left = j.hom.left ≫ g.hom.left ≫ k.left
    rw [← Category.assoc gd.hom.left, ← Category.assoc j.hom.left]
    exact congrArg (fun q : (component T c).obj.left ⟶ Y.obj.left => q ≫ k.left)
      (componentHomTo_ι g.hom.left c d rfl)
  rw [← hk]
  exact Quotient.sound ⟨(R.homTupleCompIso (i ≫ b).hom.left (Over.w (i ≫ b).hom)
    gd.hom.left (Over.w gd.hom) k').symm⟩

private theorem exists_liftClass_eq (b : Y ⟶ S) (v : Class Y U)
    (hv : ((tower).obj (op Y)).map f v = coarseClass b x) :
    ∃ k : Over.mk b.hom.left ⟶ R.cover.obj, liftClass R b k = v := by
  classical
  have hl (c : _root_.ConnectedComponents Y.obj.left) :
      ∃ k : Over.mk (componentInclusion Y c ≫ b).hom.left ⟶ R.cover.obj,
        Quotient.mk _ (liftTuple R (componentInclusion Y c ≫ b) k) = v c := by
    let b' := componentInclusion Y c ≫ b
    obtain ⟨y, hy⟩ := Quotient.exists_rep (v c)
    have hc : Quotient.mk (WithAwayLevel.setoid (Dat := Dat) (P := P)
        (s := (component Y c).obj.hom) (hAway := hAway) (compatibility := compatibility) W)
        (y.translate f) =
        Quotient.mk _ (x.pullbackOver b'.hom.left (Over.w b'.hom)) := by
      have hvc := congrFun hv c
      change (WithAwayLevel.connectedClassTower (Dat := Dat) (P := P)
        (s := (component Y c).obj.hom) (hAway := hAway)
        (compatibility := compatibility)).map f (v c) = _ at hvc
      rw [← hy] at hvc
      exact hvc
    obtain ⟨e⟩ := Quotient.exact hc
    let E := R.testHomEquiv b'.hom.left (Over.w b'.hom)
    let k := E.symm e.moveRefinement
    have hk : (R.homRefinement b'.hom.left (Over.w b'.hom) k).val =
        e.moveRefinement.val := congrArg Subtype.val (E.apply_symm_apply _)
    refine ⟨k, ?_⟩
    rw [← hy]
    change Quotient.mk _ (WithAwayLevel.mk _ (R.homRefinement _ _ k).val) = Quotient.mk _ y
    rw [hk]
    exact Quotient.sound ⟨e.moveRefinementIso.symm⟩
  choose k hk using hl
  let l := componentDesc Y.obj.left (fun c => (k c).left)
  have hl' : l ≫ R.cover.obj.hom = b.hom.left := by
    apply component_hom_ext Y.obj.left
    intro c
    rw [← Category.assoc, componentι_componentDesc]
    exact Over.w (k c)
  refine ⟨Over.homMk l hl', ?_⟩
  funext c
  change Quotient.mk _ (liftTuple R (componentInclusion Y c ≫ b)
    (R.compLift b.hom.left (componentInclusion Y c).hom.left (Over.homMk l hl'))) = v c
  rw [show R.compLift b.hom.left (componentInclusion Y c).hom.left (Over.homMk l hl') = k c
    from Over.OverMorphism.ext (componentι_componentDesc _ _ c)]
  exact hk c

private theorem represents_component (RW : IntegralRepresentation Dat P hAway compatibility W)
    (c : _root_.ConnectedComponents RW.scheme.obj.left) (b : Y ⟶ component RW.scheme c)
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := (component RW.scheme c).obj.hom)
      hAway compatibility W) (hx : Quotient.mk _ x = RW.universalClass c) :
    RW.represents.hom.app (op Y) (ULift.up (b ≫ componentInclusion RW.scheme c)) =
      coarseClass b x := by
  let g := b ≫ componentInclusion RW.scheme c
  rw [RW.represents_hom_app]
  funext d
  have hg : componentMap g.hom.left d = c := by
    change componentMap (b.hom.left ≫ (componentInclusion RW.scheme c).hom.left) d = c
    rw [componentMap_comp]
    exact PrimeLocalBases.componentMap_componentInclusion RW.scheme c _
  change (WithAwayLevel.classTowerPullback Dat P hAway compatibility g).app W
    RW.universalClass d = _
  rw [WithAwayLevel.classTowerPullback_app_eq Dat P hAway compatibility g W _ d c hg, ← hx]
  have hcomp : componentHomTo g d c hg = componentInclusion Y d ≫ b := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    symm
    apply componentHomTo_unique g.hom.left d c hg
    exact Category.assoc _ _ _
  rw [hcomp]
  rfl

private theorem represents_levelMap
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (RW : IntegralRepresentation Dat P hAway compatibility W) (f : U ⟶ W) (u : Y ⟶ RU.scheme) :
    RW.represents.hom.app (op Y) (ULift.up (u ≫ RU.levelMap f RW)) =
      ((tower).obj (op Y)).map f (RU.represents.hom.app (op Y) (ULift.up u)) := by
  let u' : (uliftYoneda.{1}.obj RU.scheme).obj (op Y) := ULift.up u
  have hmap := congrArg (fun η : uliftYoneda.{1}.obj RU.scheme ⟶ uliftYoneda.{1}.obj RW.scheme =>
    η.app (op Y) u') (RU.uliftYoneda_map_levelMap f RW)
  change ULift.up (u ≫ RU.levelMap f RW) = RW.represents.inv.app (op Y)
    (((tower).obj (op Y)).map f (RU.represents.hom.app (op Y) (ULift.up u))) at hmap
  rw [hmap]
  exact Iso.inv_hom_id_apply (RW.represents.app (op Y)) _

private theorem represents_pullback
    (RU : IntegralRepresentation Dat P hAway compatibility U) (u : Y ⟶ RU.scheme) (g : T ⟶ Y) :
    RU.represents.hom.app (op T) (ULift.up (g ≫ u)) =
      ((tower).map g.op).app U (RU.represents.hom.app (op Y) (ULift.up u)) := by
  let u' : (uliftYoneda.{1}.obj RU.scheme).obj (op Y) := ULift.up u
  exact RU.represents.hom.naturality_apply g.op u'

private theorem levelMap_component
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (RW : IntegralRepresentation Dat P hAway compatibility W) (f : U ⟶ W)
    (c : _root_.ConnectedComponents RW.scheme.obj.left) :
    let b := pullback.snd (RU.levelMap f RW).hom.left (componentInclusion RW.scheme c).hom.left
    IsFinite b ∧ Etale b := by
  classical
  let S := component RW.scheme c
  let ι := componentInclusion RW.scheme c
  obtain ⟨x, hx⟩ := Quotient.exists_rep (RW.universalClass c)
  let R := TameRefinementCover.ofLevel x.level f
  let z := R.cover.obj.hom
  let Z : PrimeLocalBases K p :=
    ⟨Over.mk (z ≫ S.obj.hom), LocallyOfFiniteType.isLocallyNoetherian z⟩
  let zS : Z ⟶ S := ObjectProperty.homMk (Over.homMk z rfl)
  let eZ : Over.mk zS.hom.left ⟶ R.cover.obj := Over.homMk (𝟙 _) (Category.id_comp _)
  let vZ := liftClass R zS eZ
  let u : Z ⟶ RU.scheme := (RU.represents.inv.app (op Z) vZ).down
  have hu : RU.represents.hom.app (op Z) (ULift.up u) = vZ :=
    Iso.inv_hom_id_apply (RU.represents.app (op Z)) vZ
  have hu' : u ≫ RU.levelMap f RW = zS ≫ ι := by
    apply ULift.up_injective
    apply (RW.represents.app (op Z)).toEquiv.injective
    change RW.represents.hom.app (op Z) (ULift.up (u ≫ RU.levelMap f RW)) =
      RW.represents.hom.app (op Z) (ULift.up (zS ≫ ι))
    rw [represents_levelMap, hu, liftClass_translate, represents_component RW c zS x hx]
  let a := pullback.fst (RU.levelMap f RW).hom.left ι.hom.left
  let b := pullback.snd (RU.levelMap f RW).hom.left ι.hom.left
  let q := pullback.lift u.hom.left z (congrArg (fun m => m.hom.left) hu')
  have hq : q ≫ b = z := pullback.lift_snd _ _ _
  have : IsOpenImmersion ι.hom.left :=
    inferInstanceAs (IsOpenImmersion (componentι RW.scheme.obj.left c))
  have : IsOpenImmersion a :=
    inferInstanceAs (IsOpenImmersion (pullback.fst (RU.levelMap f RW).hom.left ι.hom.left))
  let B : PrimeLocalBases K p :=
    ⟨Over.mk (b ≫ S.obj.hom), isLocallyNoetherian_of_isOpenImmersion a⟩
  let bS : B ⟶ S := ObjectProperty.homMk (Over.homMk b rfl)
  let aU : B ⟶ RU.scheme := ObjectProperty.homMk (Over.homMk a (by
    change a ≫ RU.scheme.obj.hom = b ≫ S.obj.hom
    calc
      a ≫ RU.scheme.obj.hom = (a ≫ (RU.levelMap f RW).hom.left) ≫ RW.scheme.obj.hom := by
        rw [Category.assoc, Over.w]
      _ = (b ≫ ι.hom.left) ≫ RW.scheme.obj.hom := by rw [pullback.condition]
      _ = b ≫ S.obj.hom := by rw [Category.assoc, Over.w]))
  have ha : aU ≫ RU.levelMap f RW = bS ≫ ι := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact pullback.condition
  let vB := RU.represents.hom.app (op B) (ULift.up aU)
  have hvB : ((tower).obj (op B)).map f vB = coarseClass bS x := by
    rw [← represents_levelMap RU RW f aU, ha, represents_component RW c bS x hx]
  obtain ⟨k, hk⟩ := exists_liftClass_eq R bS vB hvB
  let i : B ⟶ Z := ObjectProperty.homMk (Over.homMk k.left (by
    change k.left ≫ z ≫ S.obj.hom = b ≫ S.obj.hom
    rw [← Category.assoc, Over.w k]
    rfl))
  have hi : i ≫ zS = bS := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact Over.w k
  have hka : i ≫ u = aU := by
    apply ULift.up_injective
    apply (RU.represents.app (op B)).toEquiv.injective
    change RU.represents.hom.app (op B) (ULift.up (i ≫ u)) = vB
    rw [represents_pullback, hu, liftClass_pullback]
    refine (liftClass_congr R hi ?_).trans hk
    exact Category.comp_id _
  have hret : k.left ≫ q = 𝟙 _ := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      exact congrArg (fun m => m.hom.left) hka
    · rw [Category.assoc, hq, Category.id_comp]
      exact Over.w k
  have : IsSeparated (q ≫ b) := hq ▸ inferInstanceAs (IsSeparated z)
  have : LocallyOfFiniteType (q ≫ b) := hq ▸ inferInstanceAs (LocallyOfFiniteType z)
  have : FormallyUnramified (q ≫ b) := hq ▸ inferInstanceAs (FormallyUnramified z)
  have : IsSeparated q := IsSeparated.of_comp q b
  have : LocallyOfFiniteType q := locallyOfFiniteType_of_comp q b
  have : FormallyUnramified q := FormallyUnramified.of_comp q b
  have : IsClosedImmersion (k.left ≫ q) := hret ▸ inferInstanceAs (IsClosedImmersion (𝟙 _))
  have : Etale (k.left ≫ q) := hret ▸ inferInstanceAs (Etale (𝟙 _))
  have : IsClosedImmersion k.left := IsClosedImmersion.of_comp k.left q
  have : Etale k.left := Etale.of_comp k.left q
  have hb : k.left ≫ z = b := Over.w k
  change IsFinite b ∧ Etale b
  exact ⟨hb ▸ inferInstanceAs (IsFinite (k.left ≫ z)),
    hb ▸ inferInstanceAs (Etale (k.left ≫ z))⟩

/-- Translation to the conjugate level induces an isomorphism of integral moduli functors. -/
def integralLevelFunctorConjugationIso (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (P : Prerequisites.{0}) (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0}) (U : TameLevel D p)
    (g : TameGroup D p) :
    let : Module.Finite ℚ A := D.finite_rat
    integralLevelFunctor Dat P hAway compatibility U ≅
      integralLevelFunctor Dat P hAway compatibility (CompactOpenLevel.conjugate U g) := by
  let : Module.Finite ℚ A := D.finite_rat
  exact (WithAwayLevel.classTowerPresheaf Dat P hAway compatibility).flip.mapIso
    (CompactOpenLevel.conjugationIso U g)

end

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n} {p : ℕ}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    [Fact p.Prime]

/-- The Yoneda level map of integral Harris moduli schemes is finite and étale. -/
theorem integralLevelMapFiniteEtale (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (P : Prerequisites.{0}) {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0}) :
    IntegralLevelMapFiniteEtaleStatement Dat P hAway compatibility := by
  intro U W f _ _ RU RW
  let cover := componentOpenCover RW.scheme.obj.left
  exact ⟨IsZariskiLocalAtTarget.of_openCover (P := @IsFinite) cover
      (fun c => (levelMap_component RU RW f c).1),
    IsZariskiLocalAtTarget.of_openCover (P := @Etale) cover
      (fun c => (levelMap_component RU RW f c).2)⟩

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
