import Langlands.Ngo.TwistedCentralizerAction
import Langlands.Ngo.TwistedCentralizerStructureProof
import Langlands.Ngo.Endoscopy.FormProof
import Langlands.Ngo.TwistedCentralizerComparisonProof
import Langlands.GroupScheme.SectionTorsorTwistReduction

/-! # Descent of the Lie point through the twisted torsor -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.Lie
open Langlands.GroupScheme.ActionStabilizer Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj
universe u v w z

namespace Langlands.GroupScheme.ActionStabilizer.SectionTorsorTwist

open TwistBaseChange
attribute [local instance] TwistBaseChange.action

private lemma range_comp {X Y Z : Scheme.{u}} (p : X ⟶ Y) [Surjective p] (x : Y ⟶ Z) :
    Set.range (p ≫ x) = Set.range x := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨p t, rfl⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨s, rfl⟩ := (inferInstance : Surjective p).surj t
    exact ⟨s, rfl⟩

/-- The projections of a common cover see exactly the same image in the target. -/
theorem range_eq {S : Scheme.{u}} {G : GroupScheme S} {Z C T : Over S}
    [b : ModObj G.X Z] {χ : Z ⟶ C} {ε : C ⟶ Z}
    {f : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}
    {c : T ⟶ C} {Q : FppfTorsor ((baseChange c.left).obj (fibreGroup b ε))}
    {L : QuotientObject.Fiber G Z T} (H : SectionTorsorTwist χ ε f c Q L) :
    Set.range (point T.hom Z H.B.P.X H.B.a.hom).left =
      Set.range (point T.hom Z L.P.X L.a.hom).left := by
  have hs (Y : Over T.left) : Surjective (snd Q.X Y).left :=
    inferInstanceAs (Surjective (Limits.pullback.snd Q.X.hom Y.hom))
  have := H.isIso_pair
  have hq : Surjective H.q.left := by
    rw [← lift_snd (fst Q.X L.P.X) H.q, Over.comp_left]
    have := hs H.B.P.X
    infer_instance
  have he : H.q.left ≫ (point T.hom Z H.B.P.X H.B.a.hom).left =
      (snd Q.X L.P.X).left ≫ (point T.hom Z L.P.X L.a.hom).left := by
    change H.q.left ≫ H.B.a.hom.left ≫ Limits.pullback.fst Z.hom T.hom =
      (snd Q.X L.P.X).left ≫ L.a.hom.left ≫ Limits.pullback.fst Z.hom T.hom
    rw [← Category.assoc, ← Category.assoc, ← Over.comp_left, H.descend, Over.comp_left]
  have := hs L.P.X
  refine (range_comp H.q.left (point T.hom Z H.B.P.X H.B.a.hom).left).symm.trans ?_
  rw [he]
  exact range_comp (snd Q.X L.P.X).left (point T.hom Z L.P.X L.a.hom).left

end Langlands.GroupScheme.ActionStabilizer.SectionTorsorTwist

namespace Langlands.Ngo

theorem actsOnQuotient {S : Scheme.{u}} {G : GroupScheme S} [IsAffineHom G.X.hom]
    {Z C : Over S} {b : SchemeAction G Z} {χ : Z ⟶ C} {ε : C ⟶ Z}
    [IsAffineHom (fibreGroup b ε).X.hom] [IsCommMonObj (fibreGroup b ε).X]
    {r : (baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b}
    (hr : IsEquivariantExtension b χ ε r) : ActsOnQuotient b χ ε r := by
  intro T c Q L hL
  obtain ⟨H⟩ := sectionTorsorTwist (b := b) χ ε r hr c Q L hL
  exact ⟨H, H.range_eq⟩

private theorem act_of_unique {S : Scheme.{u}} {G : GroupScheme S} [IsAffineHom G.X.hom]
    {Z C : Over S} {b : SchemeAction G Z} {χ : Z ⟶ C} {ε : C ⟶ Z}
    [IsAffineHom (fibreGroup b ε).X.hom] [IsCommMonObj (fibreGroup b ε).X]
    {R : Type v} {M : R → Prop}
    {N : R → ((baseChange χ.left).obj (fibreGroup b ε) ⟶ stabilizerGroup b) → Prop}
    (h : ∃ q, M q ∧ (∃! r, N q r) ∧ ∀ r, N q r → IsEquivariantExtension b χ ε r) :
    ∃ q, M q ∧ ∃ r, N q r ∧ IsEquivariantExtension b χ ε r ∧ ActsOnQuotient b χ ε r := by
  obtain ⟨q, hq, ⟨r, hr, _⟩, he⟩ := h
  exact ⟨q, hq, r, hr, he r hr, actsOnQuotient (he r hr)⟩

theorem twistedCentralizerAction : TwistedCentralizerActionStatement.{u,v,w,z} :=
  fun {_k} [_] {G} [_] {p} hc {_X} [_] {_I} [_] {_Y} [_] {_P _e S f _D} [_]
    {_ρ _a A _β B _V _W U χ ε} K =>
    @act_of_unique S B.bundle
      (B.isReductive (p.isConnectedReductive.isReductive.baseChange f)).isAffineHom
      U.X A.base.bundle U.adjointAction K.pair.characteristic K.pair.sectionMap
      (twistedCentralizerStructure hc K).1 (twistedCentralizerStructure hc K).2.2.1
      ((baseChange χ.left).obj (regularCentralizer (adjointAction G) ε) ⟶
        universalCentralizer (adjointAction G))
      (IsSectionExtension (adjointAction G) χ ε (lieRegular p (adjointAction G)))
      K.IsCentralizerComparison (twistedCentralizerComparison hc K)

end Langlands.Ngo
