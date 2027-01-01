import Langlands.Endoscopy.CoTempered.InitialComponentInduction
import Langlands.Representation.Aubert.General.RationalLeviNormTopology

/-! # Dense comparison for a Levi with exchanged supports -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.Twisted Aubert.Twisted.IndexTwo
open Aubert.General Aubert.General.RationalPointFamily InitialComponentInduction
open scoped CategoryTheory.MonObj NNReal
universe u v
attribute [local instance] LocalGroup.identity_locallyCompactSpace
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false

/-- A single irreducible admissible support suffices for the full dense comparison
if the outside involution preserves the rational norms. -/
def InitialComponentSwappedStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : LocalGroup.{u}} [NonarchimedeanGroup L.X] [NonarchimedeanGroup L.identity.toSubgroup]
    {E : RationalRealization F L.identity.toSubgroup} (D : IndexTwo L.identity.toSubgroup)
    {M : Subgroup L.X} {R Q : IndexTwo.Parabolic L.identity M} (O : E.OppositeChart R Q)
    (hε : D.ε ∈ M),
    let H := L.identity.toSubgroup.subgroupOf M
    let e := (GroupTransport.subgroupEquiv E.equiv O.data.pointM).trans
      (leviIntersection L.identity.toSubgroup M)
    let ν := leviRationalNormCharacters E.chart.i E.chart.ν O.s
    (∀ j (x : H), ν j (e.symm ((D.levi M hε).conjugation x)) = ν j (e.symm x)) →
    ∀ (A : SmoothRep.{0,u,max (u+1) v} ℂ M) (B : SmoothRep.{0,u,max (u+1) v} ℂ H),
      B.IsIrreducible → B.IsAdmissible →
      (D.levi M hε).SupportModel A.representation B.representation → Generic.{u,v} R Q A

end Langlands.Endoscopy.CoTempered
