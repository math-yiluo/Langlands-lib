import Langlands.Ngo.Local.CameralPicard
import Langlands.Ngo.Local.DiscComparison
import Langlands.Ngo.RegularCentralizerComparison

/-! # The local Picard group of a regular centralizer on the disc -/

noncomputable section
set_option autoImplicit false
universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))
  (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum)
  (ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G)
  (a : DiscParameter K p)

section
variable [IsCommMonObj (regularCentralizer b ε).X]

/-- The local regular centralizer as a commutative group scheme. -/
def discGroup : CommGroupScheme (Spec (CommRingCat.of (PowerSeries K))) where
  X := (localCentralizer p b ε a).X

theorem discGroup_toGrp : (discGroup p b ε a).toGrp = localCentralizer p b ε a := rfl

instance discGroup_affine : IsAffine (discGroup p b ε a).toGrp.X.left :=
  @isAffine_of_isAffineHom _ _ (localCentralizer p b ε a).X.hom
    (localCentralizer_affine p b ε a) (inferInstanceAs (IsAffine (Spec (CommRingCat.of (PowerSeries K)))))

variable [Smooth (regularCentralizer b ε).X.hom]

instance discGroup_smooth : Smooth (discGroup p b ε a).toGrp.X.hom :=
  localCentralizer_smooth p b ε a

set_option maxHeartbeats 1000000 in
/-- The full cameral conclusion with a comparison obtained on this disc. -/
def DiscPicardResult : Prop :=
  ∃ (j : affinePointFunctor (localCentralizer p b ε a) ⟶
      FixedWeil.pointFunctor (cameralAction (discArc p a)) (characterAction p.rootDatum))
    (hj : IsIso (Functor.whiskerLeft
      (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j)),
    FixedWeil.TangentComparison j ∧
    CameralPicardResult (discArc p a) (discGroup p b ε a) j hj

set_option maxHeartbeats 1500000 in
theorem discPicard_of_comparison [IsAlgClosed K]
    (hp : CameralPicardStatement.{u,u,u}) (h : GoodCharacteristic k p.base)
    (ha : GenericRegular p a)
    (hc : HasDiscComparison (discArc p a) (localCentralizer p b ε a)) :
    DiscPicardResult p b ε a := by
  obtain ⟨⟨_, _⟩, _, _⟩ := pinning_lattices p
  have := p.isReduced
  have hK : GoodCharacteristic K p.base := goodCharacteristic_extension h
  exact ⟨hc.choose, hc.choose_spec.2, hc.choose_spec.1,
    hp K _ _ _ p.rootDatum p.base hK (discArc p a) (discArc_regular p a ha)
      (discGroup p b ε a) hc.choose hc.choose_spec.2 hc.choose_spec.1⟩

theorem discPicard_of_root [IsAlgClosed K]
    (hp : CameralPicardStatement.{u,u,u}) (h : GoodCharacteristic k p.base)
    (ha : GenericRegular p a)
    (e : affinePointFunctor (regularCentralizer b ε) ≅ Cameral.rootFunctor k p.rootDatum) :
    DiscPicardResult p b ε a :=
  discPicard_of_comparison p b ε a hp h ha
    (hasDiscComparison_localCentralizer p b ε a h ha e)

theorem DiscPicardResult.finite (r : DiscPicardResult p b ε a) :
    Module.Finite (PowerSeries K) (cameralAlgebra (discArc p a)) :=
  r.choose_spec.choose_spec.2.choose

set_option maxHeartbeats 1500000 in
theorem DiscPicardResult.dimension (r : DiscPicardResult p b ε a) :
    haveI := r.finite p b ε a
    (∃ D : IndSchemePresentation (k := CommRingCat.of K)
      (localPicard p b ε a ⋙ forget CommGrpCat), D.FiniteType) ∧
    (∀ D : IndSchemePresentation (k := CommRingCat.of K)
      (localPicard p b ε a ⋙ forget CommGrpCat),
      D.dim = (↑(↑(lieDefectDimension (discArc p a)) : ℕ∞) : WithBot ℕ∞)) ∧
    (∃ x, IsCameralLift (discArc p a) x) ∧
    ∀ x, IsCameralLift (discArc p a) x →
      ∃ hx : HasFreeOrbit (LaurentSeries K) (toralAction K p.rootDatum) x,
        2 * lieDefectDimension (discArc p a) + cameralConductor p.rootDatum x hx =
          discriminantOrder (discArc p a) := by
  have t := r.choose_spec.choose_spec.2.choose_spec
  have d := t.2.2
  have l := d.2.2.2
  refine ⟨d.1, d.2.1, l.1, fun x hx => ?_⟩
  exact ⟨(l.2 x hx).choose, (l.2 x hx).choose_spec.2.1⟩

end

set_option maxHeartbeats 1500000 in
theorem discPicard_of_factorization [IsAlgClosed K]
    (hp : CameralPicardStatement.{u,u,u}) (hr : RegularCentralizerComparisonStatement.{u})
    (hc : CameralComparisonStatement.{u}) (hf : CameralFactorizationStatement.{u})
    (h : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε) (ha : GenericRegular p a) :
    haveI := (hr k G p h b hb χ hχ ε hε).1
    haveI := (hr k G p h b hb χ hχ ε hε).2.1
    DiscPicardResult p b ε a := by
  have := (hr k G p h b hb χ hχ ε hε).1
  have := (hr k G p h b hb χ hχ ε hε).2.1
  exact discPicard_of_comparison p b ε a hp h ha
    (hasDiscComparison_of_factorization p b χ ε a hc hf h hb hχ hε ha)

end Langlands.Ngo.Local
