import Langlands.Endoscopy.Rigid.Global.MatchedPairing

/-! # Transport of the refinement in the local rigid factor -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative Galois
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data
open Stabilization.Elliptic Stabilization.StandardModel Stabilization.Geometric PlusDescent
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000

section Pull

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  {X Y : TorusObject k} {H : ReductiveObject k} [IsAffineHom H.Gbar.X.hom]
  {hH : H.IsValid L} {z : ReductiveDualPlus hH} {j : Y.Sbar.toGrp ⟶ H.Gbar}
  {t : TorusDualPlus (K := L) Y}

theorem transported_pull (ht : IsTransportedRefinement hH z Y j t)
    (f : X.S ⟶ Y.S) (b : X.Sbar ≅ Y.Sbar) (h : X.q ≫ b.hom = f ≫ Y.q) :
    IsTransportedRefinement hH z X (CommGroupScheme.groupHom b.hom ≫ j)
      (torusPlusPull (X := X) (Y := Y) f b.hom h t) := by
  obtain ⟨p, ⟨g, e, he, hp⟩, hv⟩ := ht
  refine ⟨p.comp (latticeMap b.hom), ⟨g, (CommGroupScheme.baseChange
    (algebraBaseMap k L)).mapIso b ≪≫ e, ?_, ?_⟩, ?_⟩
  · rw [_root_.CategoryTheory.Functor.map_comp, Category.assoc, he, ← Category.assoc]
    rfl
  · intro x
    rw [LinearMap.comp_apply, hp]
    change (chosenChoice k H.Gbar hH.reductive_bar).projection L
      ((x ≫ (CommGroupScheme.baseChange (algebraBaseMap k L)).map b.hom) ≫ e.hom) = _
    rw [Category.assoc]
    rfl
  · intro x
    exact hv (latticeMap b.hom x)

end Pull

variable {F : Type} [Field F] [NumberField F]

namespace TorusMatch

variable {G : GroupScheme (Spec (CommRingCat.of F))} {B : CoverDiagram G}
  {a : CompatibleChoices B.p} {H : Component F} {b : Choice F H.G}
  {e : b.lattice (AlgebraicClosure F) ≃ₗ[ℤ] a.source.lattice (AlgebraicClosure F)}
  {Z : EndoscopicCenter B a H b e} {s : Choice F G} (w : TorusMatch Z s) (v : Place F)

local notation "U" => B.groupTorusPair s
local notation "V" => Z.choices.torusPair Z.valid
local notation "Hv" => completedReductivePair Z.pair v
local notation "Ev" => CommGroupScheme.baseChange (algebraBaseMap F (Completion v))

/-- The local inclusion of the matched quotient torus in the endoscopic quotient. -/
def quotientInclusion : (completedPair U v).Sbar.toGrp ⟶ (Hv).Gbar :=
  CommGroupScheme.groupHom (completionMap v w.ubar.hom) ≫ atCompletion v Z.choices.target.inclusion

theorem quotientInclusion_square :
    CommGroupScheme.groupHom (completionMap v w.u.inv ≫ (completedPair U v).q) ≫
      w.quotientInclusion v = atCompletion v b.inclusion ≫ (Hv).q := by
  have hsq : (completionMap v w.u.inv ≫ (completedPair U v).q) ≫ completionMap v w.ubar.hom =
      completionMap v Z.choices.torusMap := by
    have h := torus_square_atCompletion (X := U) (Y := V) w.comm v
    rw [Category.assoc, h, ← Category.assoc]
    unfold completionMap
    erw [← _root_.CategoryTheory.Functor.map_comp, w.u.inv_hom_id,
      _root_.CategoryTheory.Functor.map_id, Category.id_comp]
    rfl
  have hj : atCompletion v b.inclusion ≫ (Hv).q =
      CommGroupScheme.groupHom (completionMap v Z.choices.torusMap) ≫
        atCompletion v Z.choices.target.inclusion := square_atCompletion Z.choices.comm v
  rw [hj, ← hsq, quotientInclusion, ← Category.assoc]
  rfl

theorem transported [IsAffineHom (Hv).Gbar.X.hom]
    (z : ReductiveDualPlus (completedReductivePair_valid Z.pair v Z.valid)) :
    IsTransportedRefinement (completedReductivePair_valid Z.pair v Z.valid) z
      (completedPair U v) (w.quotientInclusion v)
      (torusPlacePull (X := U) (Y := V) (v := v) w.u.hom w.ubar.hom w.comm
        (restrictAtPlace Z.valid Z.choices v z)) :=
  transported_pull (X := completedPair U v) (Y := completedPair V v)
    (restrictAtPlace_transported Z.valid Z.choices v z) (completionMap v w.u.hom)
    ((Ev).mapIso w.ubar) (torus_square_atCompletion (X := U) (Y := V) w.comm v)

end TorusMatch

namespace RefinedFamily

variable {S : Langlands.Endoscopy.Global.Setting F} {D : S.Datum}
  {R : Langlands.Endoscopy.Global.Realization D} {B : CoverDiagram S.twist.star.G}
  {a : CompatibleChoices B.p} {l : CommonLift D S.dualModel a} {b : Choice F R.group.G}
  (P : RefinedFamily R l b) {s : Choice F S.twist.star.G} (w : TorusMatch P.center s)
  {v : Place F} {c : CentralAdjustment (D.localizeStandard v)} (r : l.LocalFactors c)

theorem matchedPoint_transported [IsAffineHom (completedReductivePair P.center.pair v).Gbar.X.hom] :
    IsTransportedRefinement (completedReductivePair_valid P.center.pair v P.center.valid)
      (P.refinement r) (completedPair (B.groupTorusPair s) v) (w.quotientInclusion v)
      (P.matchedPoint w r) := w.transported v (P.refinement r)

end RefinedFamily

end Langlands.Endoscopy.Rigid.Global
