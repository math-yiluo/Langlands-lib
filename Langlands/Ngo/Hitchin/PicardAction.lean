import Langlands.Ngo.Hitchin.CentralizerAction
import Langlands.GroupScheme.TorsorTwistProof
import Langlands.GroupScheme.TorsorTwistMap

/-! # Twisting Higgs pairs by centralizer torsors -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

open scoped HiggsPair

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]
  (A : StabilizerEvaluation (G := G) b χ J.toGrp)

namespace HiggsFiber

variable (R : Picard X J a) (P : HiggsFiber X a χ h)

/-- A quotient of the product by the simultaneous left action. -/
def twistBundle : letI := P.action A; TwistedTorsor R P.pair.bundle := by
  letI := P.action A
  have : IsAffineHom (familyGroup X G S).X.hom := by
    change IsAffineHom (pullback.snd G.X.hom (family X S).hom)
    exact isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback G.X.hom (family X S).hom) ‹IsAffineHom G.X.hom›
  have : IsAffineHom (centralizer X J a).X.hom := by
    change IsAffineHom (pullback.snd J.X.hom a.left)
    exact isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback J.X.hom a.left) ‹IsAffineHom J.X.hom›
  exact (twistedTorsorStatement R P.pair.bundle (P.action_commute A)).some

/-- The field descends because the centralizer fixes it. -/
def twistPair : Higgs X G V S :=
  letI := P.action A
  let D := P.twistBundle A R
  ⟨D.Q, D.descend P.pair.fieldMap (P.action_field A)⟩

/-- The quotient map into the bundle of the twisted pair. -/
def twistQuotient : R.X ⊗ P.pair.bundle.X ⟶ (P.twistPair A R).bundle.X :=
  letI := P.action A
  (P.twistBundle A R).q

@[reassoc] theorem twist_field :
    P.twistQuotient A R ≫ (P.twistPair A R).fieldMap.hom =
      snd R.X P.pair.bundle.X ≫ P.pair.fieldMap.hom := by
  let _ := P.action A
  exact (P.twistBundle A R).q_descend P.pair.fieldMap (P.action_field A)

theorem twist_parameter : characteristicParameter X χ h (P.twistPair A R) = a := by
  apply Over.OverMorphism.ext
  let s := snd R.X P.pair.bundle.X
  let q := P.twistQuotient A R
  have : EffectiveEpi s.left := by
    change EffectiveEpi (pullback.snd R.X.hom P.pair.bundle.X.hom)
    infer_instance
  have he := characteristicParameter_fac X χ h P.pair
  rw [P.parameter] at he
  have hf := congrArg (fun f => f.left) (P.twist_field A R)
  have hq : q.left ≫ (P.twistPair A R).bundle.X.hom = s.left ≫ P.pair.bundle.X.hom :=
    (Over.w q).trans (Over.w s).symm
  rw [← cancel_epi P.pair.bundle.X.hom, ← cancel_epi s.left, ← Category.assoc, ← hq,
    Category.assoc, characteristicParameter_fac, he, ← Category.assoc, ← Category.assoc]
  rw [Over.comp_left, Over.comp_left] at hf
  exact congrArg (· ≫ pullback.fst V.hom (family X S).hom ≫ χ.left) hf

/-- The twisted pair in the same characteristic fibre. -/
def twist : HiggsFiber X a χ h := ⟨P.twistPair A R, P.twist_parameter A R⟩

variable {R P} {R' : Picard X J a} {P' : HiggsFiber X a χ h}

/-- Change both factors by isomorphisms and descend the resulting bundle map. -/
def twistMap (u : R ⟶ R') (v : P ⟶ P') : P.twist A R ⟶ P'.twist A R' := by
  letI := P.action A
  letI := P'.action A
  let D := P.twistBundle A R
  let E := P'.twistBundle A R'
  have hv : TwistedTorsor.Compatible (centralizer X J a).toGrp v.hom.bundleMap :=
    action_compatible (P := P) (Q := P') A v.hom
  exact InducedCategory.homMk
    ⟨D.map E u v.hom.bundleMap hv,
      D.map_descend E u v.hom.bundleMap hv P.pair.fieldMap P'.pair.fieldMap
        (P.action_field A) (P'.action_field A) v.hom.comm⟩

end HiggsFiber

/-- The twisting bifunctor on the groupoids over one parameter. -/
def picardAction (a : Parameter X C S) (h : HiggsPair.Invariant G χ) :
    Picard X J a × HiggsFiber X a χ h ⥤ HiggsFiber X a χ h where
  obj p := p.2.twist A p.1
  map f := HiggsFiber.twistMap A f.1 f.2
  map_id p := by
    let _ := p.2.action A
    apply InducedCategory.hom_ext
    apply HiggsPair.Hom.ext
    exact (p.2.twistBundle A p.1).map_id
  map_comp {p q r} f g := by
    let _ := p.2.action A
    let _ := q.2.action A
    let _ := r.2.action A
    apply InducedCategory.hom_ext
    apply HiggsPair.Hom.ext
    exact (p.2.twistBundle A p.1).map_comp (q.2.twistBundle A q.1) f.1 f.2.hom.bundleMap
      (HiggsFiber.action_compatible (P := p.2) (Q := q.2) A f.2.hom)
      (r.2.twistBundle A r.1) g.1 g.2.hom.bundleMap
      (HiggsFiber.action_compatible (P := q.2) (Q := r.2) A g.2.hom)

end Langlands.Ngo.Hitchin
