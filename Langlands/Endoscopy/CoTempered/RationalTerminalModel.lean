import Langlands.Endoscopy.CoTempered.RationalTerminalRank
import Langlands.Endoscopy.CoTempered.TerminalRestriction
import Langlands.Representation.Aubert.General.RationalAubertOppositeInduction

/-! # The finite-length rational operator model from a signed terminal comparison -/

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
universe u v

namespace Langlands.Endoscopy.CoTempered
open Aubert.General.RationalPointFamily Aubert.Twisted

namespace TerminalOperatorModel
variable {G H L : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [Group L] [TopologicalSpace L] {V W : Type v}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    {j : H →* G} {Q : ObjectProperty (SmoothRep.{0,u,v} ℂ H)}
    {J : Q.FullSubcategory ⥤ Q.FullSubcategory}
    {T : SmoothRep.{0,u,v} ℂ G ⥤ SmoothRep.{0,u,v} ℂ G}
    {χ : G →* ℂˣ} (N : TerminalOperatorModel j Q J T χ ρ σ)
    {QL : ObjectProperty (SmoothRep.{0,u,v} ℂ L)}
    [J.Additive] [J.Linear ℂ] [J.Faithful]
    (I : QL.FullSubcategory ⥤ Q.FullSubcategory) [I.Additive] [I.Linear ℂ]
    (B : ρ.IntertwiningMap ρ) (R : σ.IntertwiningMap σ) (hR : Function.Bijective R)
    (nat : ∀ f : σ.IntertwiningMap σ, N.Natural N f)

/-- Use the same identification for the operator model and the terminal functor. -/
def asTerminal : (N.model I B R hR nat).TerminalComparison N.full T where
  ident := N.ident
  natural := nat

/-- The resulting connected comparison agrees on vectors with the original
full comparison, including a possible common character. -/
theorem asTerminal_apply (x : T.obj (SmoothRep.of σ N.full)) :
    (N.asTerminal I B R hR nat).comparison x = N.total x := by
  change N.total (N.ident.symm (N.ident x)) = N.total x
  rw [Representation.Equiv.symm_apply_apply]

end TerminalOperatorModel

namespace RationalRealization

private theorem faithfulLift {A : Type*} [Category A] (P : ObjectProperty A) (T : A ⥤ A)
    (hT : ∀ X, P X → P (T.obj X)) (e : P.ι ⋙ T ⋙ T ≅ P.ι) :
    (P.lift (P.ι ⋙ T) (fun X => hT X.obj X.property)).Faithful where
  map_injective {X Y} f g h := by
    have v : T.map (P.ι.map f) = T.map (P.ι.map g) :=
      congrArg (fun w => P.ι.map w) h
    apply P.ι.map_injective
    apply (cancel_epi (e.hom.app X)).mp
    rw [← e.hom.naturality f, ← e.hom.naturality g]
    exact congrArg (fun w => T.map w ≫ e.hom.app Y) v

open scoped CategoryTheory.MonObj
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

/-- The square of the transported rational functor on the finite-length domain. -/
def actionSquare (E : RationalRealization F G)
    (hi : RationalAubertFunctorInvolutivityStatement.{u,v}) :
    (SmoothRep.finiteLengthProperty.{u,max (u+1) v} G).ι ⋙ E.aubertFunctor.{u,v} ⋙ E.aubertFunctor.{u,v} ≅
      (SmoothRep.finiteLengthProperty G).ι :=
  transportedInvolutionIso (SmoothRep.pullbackEquivalence.{u,u,max (u+1) v} E.equiv)
    (SmoothRep.finiteLengthProperty.{u,max (u+1) v} G)
    (SmoothRep.finiteLengthProperty.{u,max (u+1) v} E.chart.X)
    (fun A hA => SmoothRep.pullbackFunctor_preservesFiniteLength E.equiv A hA)
    E.chart.aubertFunctor.{u,v} (hi F E.chart.G E.chart.reductive E.chart.T E.chart.i E.chart.ν
      E.chart.maximal E.chart.generic).some

theorem actionFaithful (E : RationalRealization F G)
    (hi : RationalAubertFunctorInvolutivityStatement.{u,v}) : E.aubertAction.{u,v}.Faithful :=
  faithfulLift (SmoothRep.finiteLengthProperty G) E.aubertFunctor.{u,v} E.aubertFunctor_preservesFiniteLength
    (E.actionSquare hi)

namespace Matches
variable {H : Subgroup G} [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {E : RationalRealization F H} {D : IndexTwo H} {C : D.TerminalData E.chart.Roots}
    (m : E.Matches C.family) (t : ℕ)
    {A X A' X' : SmoothRep.{0,u,max (u+1) v} ℂ G}
    (ha : (SmoothRep.restrictSubgroup H A).HasFiniteLength)
    (ra : E.rankProperty.{u,v} t (SmoothRep.restrictSubgroup H A))
    (e : (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj A ≅ X)

include m ha ra e in
theorem target_finite : (SmoothRep.restrictSubgroup H X).HasFiniteLength := by
  let d := (m.rankIso.{u,v} t).app ⟨SmoothRep.restrictSubgroup H A,ra⟩
  let c := (C.restriction.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).app A
  exact SmoothRep.hasFiniteLength_of_iso
    (d.symm ≪≫ c.symm ≪≫ (SmoothRep.restrictSubgroupFunctor H).mapIso e)
    (E.aubertFunctor_preservesFiniteLength _ ha)

/-- The signed terminal functor compared with the rational finite-length action
at a single rank. -/
def operator : TerminalOperatorModel H.subtype (SmoothRep.finiteLengthProperty H)
    E.aubertAction.{u,v} (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)) 1
    X.representation A.representation :=
  TerminalOperatorModel.ofTerminal.{u,u,max (u+1) v} C (Fintype.card E.chart.Roots - t)
    (m.finiteRankIso.{u,v} t) ha (m.target_finite t ha ra e) ra e

variable (ha' : (SmoothRep.restrictSubgroup H A').HasFiniteLength)
    (ra' : E.rankProperty.{u,v} t (SmoothRep.restrictSubgroup H A'))
    (e' : (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj A' ≅ X')

/-- No compatibility with a choice of first constituent is required. -/
theorem operator_natural (f : A.representation.IntertwiningMap A'.representation) :
    (m.operator t ha ra e).Natural (m.operator t ha' ra' e') f :=
  TerminalOperatorModel.ofTerminal_natural.{u,u,max (u+1) v} C (Fintype.card E.chart.Roots - t)
    (m.finiteRankIso.{u,v} t) ha (m.target_finite t ha ra e) ra e
    ha' (m.target_finite t ha' ra' e') ra' e' f

variable (hi : RationalAubertFunctorInvolutivityStatement.{u,v})
    {L : Type u} [Group L] [TopologicalSpace L]
    {QL : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ L)}
    (I : QL.FullSubcategory ⥤ (SmoothRep.finiteLengthProperty.{u,max (u+1) v} H).FullSubcategory)
    [I.Additive] [I.Linear ℂ]
    (B : X.representation.IntertwiningMap X.representation)
    (R : A.representation.IntertwiningMap A.representation) (hR : Function.Bijective R)

/-- The operator and all other maps use the same full comparison. -/
def operatorModel : AubertModel.{u,max (u+1) v,u} X.representation B A.representation R :=
  letI := E.actionFaithful hi
  (m.operator t ha ra e).model I B R hR (m.operator_natural t ha ra e ha ra e)

theorem operatorModel_fullEndomorphisms :
    (m.operatorModel t ha ra e hi I B R hR).FullEndomorphisms := by
  let := E.actionFaithful hi
  exact (m.operator t ha ra e).fullEndomorphisms I B R hR
    (m.operator_natural t ha ra e ha ra e) inferInstance

/-- A terminal comparison on the constructed model using its own identification. -/
def terminalComparison :
    (m.operatorModel t ha ra e hi I B R hR).TerminalComparison A.isSmooth
      (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)) :=
  letI := E.actionFaithful hi
  (m.operator t ha ra e).asTerminal I B R hR (m.operator_natural t ha ra e ha ra e)

/-- On vectors the comparison used for summand maps is the given full isomorphism. -/
theorem terminalComparison_apply
    (x : (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj A) :
    (m.terminalComparison t ha ra e hi I B R hR).comparison x = SmoothRep.equivOfIso e x := by
  let := E.actionFaithful hi
  exact (m.operator t ha ra e).asTerminal_apply I B R hR
    (m.operator_natural t ha ra e ha ra e) x

end Matches
end RationalRealization
end Langlands.Endoscopy.CoTempered
