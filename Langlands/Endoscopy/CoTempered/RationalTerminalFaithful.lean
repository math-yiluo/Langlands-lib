import Langlands.Endoscopy.CoTempered.RationalTerminalModel
import Langlands.Endoscopy.CoTempered.RationalAubertActionExact

/-! # The signed terminal model from faithfulness of the connected action -/

noncomputable section
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
universe u v

namespace Langlands.Endoscopy.CoTempered
open Aubert.General.RationalPointFamily Aubert.Twisted
namespace RationalRealization
open scoped CategoryTheory.MonObj
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type u} [Group G] [TopologicalSpace G]

namespace Matches
variable {H : Subgroup G} [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {E : RationalRealization F H} {D : IndexTwo H} {C : D.TerminalData E.chart.Roots}
    (m : E.Matches C.family) (t : ℕ)
    {A X : SmoothRep.{0,u,max (u+1) v} ℂ G}
    (ha : (SmoothRep.restrictSubgroup H A).HasFiniteLength)
    (ra : E.rankProperty.{u,v} t (SmoothRep.restrictSubgroup H A))
    (e : (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj A ≅ X)

variable {L : Type u} [Group L] [TopologicalSpace L]
    {QL : ObjectProperty (SmoothRep.{0,u,max (u+1) v} ℂ L)}
    (I : QL.FullSubcategory ⥤ (SmoothRep.finiteLengthProperty.{u,max (u+1) v} H).FullSubcategory)
    [I.Additive] [I.Linear ℂ]
    (B : X.representation.IntertwiningMap X.representation)
    (R : A.representation.IntertwiningMap A.representation) (hR : Function.Bijective R)

/-- The operator and all other maps use the same full comparison. -/
def faithfulOperatorModel : AubertModel.{u,max (u+1) v,u} X.representation B A.representation R :=
  (m.operator t ha ra e).model I B R hR (m.operator_natural t ha ra e ha ra e)

theorem faithfulOperatorModel_fullEndomorphisms :
    (m.faithfulOperatorModel t ha ra e I B R hR).FullEndomorphisms := by
  exact (m.operator t ha ra e).fullEndomorphisms I B R hR
    (m.operator_natural t ha ra e ha ra e) inferInstance

/-- A terminal comparison on the constructed model using its own identification. -/
def faithfulTerminalComparison :
    (m.faithfulOperatorModel t ha ra e I B R hR).TerminalComparison A.isSmooth
      (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)) :=
  (m.operator t ha ra e).asTerminal I B R hR (m.operator_natural t ha ra e ha ra e)

/-- On vectors the comparison used for summand maps is the given full isomorphism. -/
theorem faithfulTerminalComparison_apply
    (x : (C.fullFunctor.{u,u,max (u+1) v} (Fintype.card E.chart.Roots - t)).obj A) :
    (m.faithfulTerminalComparison t ha ra e I B R hR).comparison x = SmoothRep.equivOfIso e x := by
  exact (m.operator t ha ra e).asTerminal_apply I B R hR
    (m.operator_natural t ha ra e ha ra e) x

/-- The model agrees with the construction using the square isomorphism. -/
theorem faithfulOperatorModel_eq (hi : RationalAubertFunctorInvolutivityStatement.{u,v}) :
    m.faithfulOperatorModel t ha ra e I B R hR = m.operatorModel t ha ra e hi I B R hR := rfl

/-- The two constructions also have the same full comparison. -/
theorem faithfulTerminalComparison_eq (hi : RationalAubertFunctorInvolutivityStatement.{u,v}) :
    m.faithfulTerminalComparison t ha ra e I B R hR =
      m.terminalComparison t ha ra e hi I B R hR := rfl

end Matches
end RationalRealization
end Langlands.Endoscopy.CoTempered
