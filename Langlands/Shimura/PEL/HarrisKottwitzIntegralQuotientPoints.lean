import Langlands.AlgebraicGeometry.FiniteFreeQuotientAffineNeighborhoods
import Langlands.AlgebraicGeometry.LocallyNoetherianComponentCoproduct
import Langlands.Shimura.PEL.HarrisKottwitzIntegralNormalAction
import Langlands.Shimura.PEL.HarrisKottwitzIntegralTameLift
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # Points of the integral Harris normal-level quotient -/

noncomputable section

open NumberField CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry
open Langlands.Shimura.PEL

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1100000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation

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
    {U W : TameLevel D p}
    (r : IntegralRepresentation Dat P hAway compatibility U)
    (hle : U.subgroup ≤ W.subgroup)

local notation "Tests" => PrimeLocalBases K p
local notation "tower" => WithAwayLevel.classTowerPresheaf Dat P hAway compatibility
local notation "Class" T:arg V:arg => ((tower).obj (op T)).obj V
local notation "forget" => CompactOpenLevel.inclusion hle
local notation "pull" f:arg => (tower).map (Quiver.Hom.op f)
local notation "F" V:arg => integralLevelFunctor Dat P hAway compatibility V

/-- The fine class of a point followed by the normal change of level. -/
def coarsePointClass {T : Tests} (a : T ⟶ r.scheme) : Class T W :=
  ((tower).obj (op T)).map forget (r.represents.hom.app (op T) (ULift.up a))

private theorem finePointClass_comp {T B : Tests} (b : B ⟶ T) (a : T ⟶ r.scheme) :
    r.represents.hom.app (op B) (ULift.up (b ≫ a)) =
      (pull b).app U (r.represents.hom.app (op T) (ULift.up a)) := by
  let z : (uliftYoneda.{1}.obj r.scheme).obj (op T) := ULift.up a
  exact NatTrans.naturality_apply r.represents.hom b.op z

theorem coarsePointClass_comp {T B : Tests} (b : B ⟶ T) (a : T ⟶ r.scheme) :
    r.coarsePointClass hle (b ≫ a) = (pull b).app W (r.coarsePointClass hle a) := by
  unfold coarsePointClass
  rw [r.finePointClass_comp]
  exact (NatTrans.naturality_apply ((tower).map b.op) forget _).symm

variable [(U.subgroup.subgroupOf W.subgroup).Normal] (hW : TameLevelSufficientlySmall D p W)
    (Q : FiniteFreeSchemeAction.EffectiveQuotient (r.residualDeckAction hle hW))

/-- Two points with the same coarse class have the same image in the quotient. -/
theorem comp_quotient_eq_of_coarsePointClass_eq {T : Tests} (a b : T ⟶ r.scheme)
    (hab : r.coarsePointClass hle a = r.coarsePointClass hle b) :
    a.hom.left ≫ Q.map = b.hom.left ≫ Q.map := by
  apply component_hom_ext T.obj.left
  intro c
  let i := PrimeLocalBases.componentInclusion T c
  let u := r.represents.hom.app (op T) (ULift.up a)
  let v := r.represents.hom.app (op T) (ULift.up b)
  have hcv := congrFun hab c
  change (WithAwayLevel.connectedClassTower (Dat := Dat) (P := P)
    (s := (PrimeLocalBases.component T c).obj.hom) (hAway := hAway)
    (compatibility := compatibility)).map forget (u c) =
      (WithAwayLevel.connectedClassTower (Dat := Dat) (P := P)
        (s := (PrimeLocalBases.component T c).obj.hom) (hAway := hAway)
        (compatibility := compatibility)).map forget (v c) at hcv
  obtain ⟨g, hg⟩ := exists_normalInverseArrow_of_equal_coarse hle (u c) (v c) hcv
  have hclass := r.class_comp_levelMap (CompactOpenLevel.normalInverseArrow W U hle g) r a
  have hd : r.represents.hom.app (op T) (ULift.up (a ≫ r.normalDeckMap hle g)) c = v c :=
    (congrFun hclass c).trans hg
  have he : i ≫ (a ≫ r.normalDeckMap hle g) = i ≫ b := by
    apply ULift.up_injective
    apply (r.represents.app (op (PrimeLocalBases.component T c))).toEquiv.injective
    change r.represents.hom.app (op _) (ULift.up (i ≫ (a ≫ r.normalDeckMap hle g))) =
      r.represents.hom.app (op _) (ULift.up (i ≫ b))
    rw [r.finePointClass_comp i (a ≫ r.normalDeckMap hle g), r.finePointClass_comp i b]
    funext d
    have := PrimeLocalBases.componentConnected (PrimeLocalBases.component T c) d
    let w : Class T U := r.represents.hom.app (op T) (ULift.up (a ≫ r.normalDeckMap hle g))
    have h₁ := WithAwayLevel.classTowerPullback_componentInclusion Dat P hAway compatibility T U w c d
    have h₂ := WithAwayLevel.classTowerPullback_componentInclusion Dat P hAway compatibility T U v c d
    have hc := congrArg (fun z =>
      (WithAwayLevel.connectedClassTowerPullback Dat P hAway compatibility
        (PrimeLocalBases.componentInclusion (PrimeLocalBases.component T c) d)).app U z) hd
    exact h₁.trans (hc.trans h₂.symm)
  have he' : i.hom.left ≫ a.hom.left ≫ (r.normalDeckMap hle g).hom.left =
      i.hom.left ≫ b.hom.left :=
    congrArg (fun k : _ ⟶ r.scheme => k.hom.left) he
  have hinv : (r.normalDeckMap hle g).hom.left ≫ Q.map = Q.map := by
    simpa only [r.residualDeckAction_mk, inv_inv] using
      Q.invariant (QuotientGroup.mk g⁻¹)
  change i.hom.left ≫ (a.hom.left ≫ Q.map) = i.hom.left ≫ (b.hom.left ≫ Q.map)
  calc i.hom.left ≫ (a.hom.left ≫ Q.map)
      = (i.hom.left ≫ a.hom.left ≫ (r.normalDeckMap hle g).hom.left) ≫ Q.map := by
          rw [Category.assoc, Category.assoc, hinv]
    _ = i.hom.left ≫ (b.hom.left ≫ Q.map) := by rw [he', Category.assoc]

/-- The structure map of the normal-level quotient is the descent of the invariant
structure map of the fine scheme. -/
abbrev quotientBase [IsLocallyNoetherian Q.scheme] : Tests :=
  ⟨Over.mk (Q.desc r.structureMap (r.residualDeckAction_over hle hW)),
    inferInstanceAs (IsLocallyNoetherian Q.scheme)⟩

/-- The quotient projection as a morphism over the prime-local base. -/
abbrev quotientProjection [IsLocallyNoetherian Q.scheme] :
    r.scheme ⟶ quotientBase r hle hW Q :=
  ObjectProperty.homMk (Over.homMk Q.map (Q.map_desc r.structureMap (r.residualDeckAction_over hle hW)))

section QuotientPoint

private theorem lifts_quotient_eq {T B B' : Tests}
    (b : B ⟶ T) (b' : B' ⟶ T) (a : B ⟶ r.scheme) (a' : B' ⟶ r.scheme)
    (v : Class T W) (ha : r.coarsePointClass hle a = (pull b).app W v)
    (ha' : r.coarsePointClass hle a' = (pull b').app W v)
    {Z : Tests} (f : Z ⟶ B) (f' : Z ⟶ B') (hf : f ≫ b = f' ≫ b') :
    (f ≫ a).hom.left ≫ Q.map = (f' ≫ a').hom.left ≫ Q.map := by
  apply r.comp_quotient_eq_of_coarsePointClass_eq hle hW Q
  rw [r.coarsePointClass_comp, r.coarsePointClass_comp, ha, ha']
  change (F W).map f.op ((F W).map b.op v) = (F W).map f'.op ((F W).map b'.op v)
  have hc : b.op ≫ f.op = b'.op ≫ f'.op := congrArg Quiver.Hom.op hf
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, hc]

private theorem lift_effectiveEpi_condition {T : Tests} (v : Class T W)
    (ℓ : IntegralTameLift forget v) (a : ℓ.test ⟶ r.scheme)
    (ha : r.coarsePointClass hle a = (pull ℓ.π).app W v) :
    ∀ {Z : Scheme.{0}} (f g : Z ⟶ ℓ.test.obj.left),
      f ≫ ℓ.π.hom.left = g ≫ ℓ.π.hom.left →
        f ≫ (a.hom.left ≫ Q.map) = g ≫ (a.hom.left ≫ Q.map) := by
  let k := ℓ.π.hom.left
  let e := pullback.fst k k
  let e' := pullback.snd k k
  let H : Tests := ⟨Over.mk (e ≫ ℓ.test.obj.hom),
    LocallyOfFiniteType.isLocallyNoetherian e⟩
  let b : H ⟶ ℓ.test := ObjectProperty.homMk (Over.homMk e rfl)
  let b' : H ⟶ ℓ.test := ObjectProperty.homMk (Over.homMk e' (by
    change e' ≫ ℓ.test.obj.hom = e ≫ ℓ.test.obj.hom
    rw [← Over.w ℓ.π.hom, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ T.obj.hom) pullback.condition.symm))
  have hb : b ≫ ℓ.π = b' ≫ ℓ.π := by
    apply ObjectProperty.hom_ext
    exact Over.OverMorphism.ext pullback.condition
  have hq : e ≫ (a.hom.left ≫ Q.map) = e' ≫ (a.hom.left ≫ Q.map) := by
    rw [← Category.assoc, ← Category.assoc]
    exact r.lifts_quotient_eq hle hW Q ℓ.π ℓ.π a a v ha ha b b' hb
  intro Z f g heq
  let w := pullback.lift f g heq
  have hw : w ≫ e = f := pullback.lift_fst f g heq
  have hw' : w ≫ e' = g := pullback.lift_snd f g heq
  calc f ≫ (a.hom.left ≫ Q.map) = w ≫ (e ≫ a.hom.left ≫ Q.map) := by
        exact (congrArg (· ≫ (a.hom.left ≫ Q.map)) hw.symm).trans (Category.assoc _ _ _)
    _ = w ≫ (e' ≫ a.hom.left ≫ Q.map) := congrArg (w ≫ ·) hq
    _ = g ≫ (a.hom.left ≫ Q.map) :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (a.hom.left ≫ Q.map)) hw')

private def finePoint {T : Tests} (v : Class T U) : T ⟶ r.scheme :=
  ((r.represents.app (op T)).toEquiv.symm v).down

omit [(U.subgroup.subgroupOf W.subgroup).Normal] in
private theorem coarsePointClass_finePoint {T : Tests} {v : Class T W}
    (ℓ : IntegralTameLift forget v) :
    r.coarsePointClass hle (r.finePoint ℓ.cls) = (pull ℓ.π).app W v := by
  have hcls : r.represents.hom.app (op ℓ.test) (ULift.up (r.finePoint ℓ.cls)) = ℓ.cls :=
    (r.represents.app (op ℓ.test)).toEquiv.apply_symm_apply ℓ.cls
  unfold coarsePointClass
  rw [hcls]
  exact ℓ.forget_cls

variable [IsLocallyNoetherian Q.scheme]

/-- A coarse class defines a point of the quotient by descending any finite étale fine lift. -/
def quotientPoint {T : Tests} (v : Class T W) : T ⟶ quotientBase r hle hW Q := by
  let ℓ := integralTameLift (Dat := Dat) (P := P) (hAway := hAway)
    (compatibility := compatibility) forget hW v
  let a := r.finePoint ℓ.cls
  have ha := r.coarsePointClass_finePoint hle ℓ
  let f := EffectiveEpi.desc ℓ.π.hom.left (a.hom.left ≫ Q.map)
    (r.lift_effectiveEpi_condition hle hW Q v ℓ a ha)
  refine ObjectProperty.homMk (Over.homMk f ?_)
  apply (cancel_epi ℓ.π.hom.left).mp
  change ℓ.π.hom.left ≫ f ≫ Q.desc r.structureMap (r.residualDeckAction_over hle hW) =
    ℓ.π.hom.left ≫ T.obj.hom
  rw [← Category.assoc, show ℓ.π.hom.left ≫ f = a.hom.left ≫ Q.map from EffectiveEpi.fac _ _ _,
    Category.assoc, Q.map_desc, Over.w a.hom, Over.w ℓ.π.hom]

private theorem quotientPoint_fac {T : Tests} (v : Class T W) :
    let ℓ := integralTameLift forget hW v
    ℓ.π.hom.left ≫ (r.quotientPoint hle hW Q v).hom.left = (r.finePoint ℓ.cls).hom.left ≫ Q.map := by
  intro ℓ
  exact EffectiveEpi.fac ℓ.π.hom.left ((r.finePoint ℓ.cls).hom.left ≫ Q.map)
    (r.lift_effectiveEpi_condition hle hW Q v ℓ _ (r.coarsePointClass_finePoint hle ℓ))

/-- Every fine lift of a coarse class gives the pullback of its quotient point. -/
theorem quotientPoint_spec {T B : Tests} (v : Class T W)
    (b : B ⟶ T) (a : B ⟶ r.scheme) (ha : r.coarsePointClass hle a = (pull b).app W v) :
    b ≫ r.quotientPoint hle hW Q v = a ≫ r.quotientProjection hle hW Q := by
  let ℓ := integralTameLift forget hW v
  let a' := r.finePoint ℓ.cls
  let k := ℓ.π.hom.left
  let e := pullback.fst k b.hom.left
  let e' := pullback.snd k b.hom.left
  let H : Tests := ⟨Over.mk (e' ≫ B.obj.hom),
    LocallyOfFiniteType.isLocallyNoetherian e'⟩
  let f' : H ⟶ B := ObjectProperty.homMk (Over.homMk e' rfl)
  let f : H ⟶ ℓ.test := ObjectProperty.homMk (Over.homMk e (by
    change e ≫ ℓ.test.obj.hom = e' ≫ B.obj.hom
    rw [← Over.w ℓ.π.hom, ← Over.w b.hom, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ T.obj.hom) pullback.condition))
  have hb : f ≫ ℓ.π = f' ≫ b := by
    apply ObjectProperty.hom_ext
    exact Over.OverMorphism.ext pullback.condition
  have hq := r.lifts_quotient_eq hle hW Q ℓ.π b a' a v (r.coarsePointClass_finePoint hle ℓ) ha f f' hb
  apply ObjectProperty.hom_ext
  apply Over.OverMorphism.ext
  change b.hom.left ≫ (r.quotientPoint hle hW Q v).hom.left = a.hom.left ≫ Q.map
  apply (cancel_epi e').mp
  rw [← Category.assoc, ← pullback.condition (f := k) (g := b.hom.left),
    Category.assoc, r.quotientPoint_fac]
  exact (Category.assoc _ _ _).symm.trans (hq.trans (Category.assoc _ _ _))

#print axioms finePointClass_comp
#print axioms coarsePointClass_comp
#print axioms comp_quotient_eq_of_coarsePointClass_eq
#print axioms lifts_quotient_eq
#print axioms lift_effectiveEpi_condition
#print axioms coarsePointClass_finePoint
#print axioms quotientPoint
#print axioms quotientPoint_fac
#print axioms quotientPoint_spec

end QuotientPoint

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
