import Langlands.Endoscopy.CoTempered.OrderedSupportAction
import Langlands.Endoscopy.CoTempered.OrderedAssembled
import Langlands.Endoscopy.CoTempered.OrderedParts
import Langlands.Representation.Aubert.Twisted.ExchangedSupports

/-! # Testing assembled comparisons on the supports of the induction -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.Twisted SmoothRep
universe g r

attribute [local instance] LocalGroup.identity_locallyCompactSpace
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedSupportPieces

/-- The one-piece and two-piece tests on the given operator models.
In the two-piece case the first tempered projector comes from an actual
support for the outside action. -/
def Tests {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : LocalGroup.{g}} [NonarchimedeanGroup L.identity.toSubgroup]
    {E : RationalRealization F L.identity.toSubgroup}
    {D : IndexTwo L.identity.toSubgroup} {C : D.TerminalData E.chart.Roots}
    {χ : L.X →* ℂˣ} {A X : SmoothRep.{0,g,max (g+1) r} ℂ L.X}
    (J : E.AssembledComparison C χ A X)
    (B : X.representation.IntertwiningMap X.representation)
    (R : A.representation.IntertwiningMap A.representation) : Prop :=
  ∀ h : Function.Bijective R,
    ∃ (H : Type g) (_ : Group H) (_ : TopologicalSpace H)
      (Q : ObjectProperty (SmoothRep.{0,g,max (g+1) r} ℂ H))
      (I : Q.FullSubcategory ⥤ (finiteLengthProperty L.identity.toSubgroup).FullSubcategory)
      (_ : I.Additive) (_ : I.Linear ℂ),
      let M := J.model I B R h
      (∃ P : OrdinaryInduction.Coefficients M.D M.I M.tempered,
        P.Regular M.ι M.temperedOperator M.operator) ∨
      (B ≠ 0 ∧ ∃ (S : OrderedParts.Split M) (U : D.Support A.representation) (p : Equiv.Perm Bool),
        (∀ x : A, hom (S.source false).hom x = U.p x) ∧
        (∀ x : A, R (U.p x) = hom (S.source (p false)).hom (R x)) ∧
        (∀ x : X, B (S.act false x) = S.act (p false) (B x)) ∧
        ∀ b, S.Regular b (p b))

end OrderedSupportPieces

/-- The source support and its complement suffice to establish the
exchange required on the dual induction, even for a twisted comparison. -/
def OrderedSupportPiecesStatement : Prop :=
  OrderedSupportActionStatement.{g,r} →
  OrdinaryInductionStatement.{g,max (g+1) r,g} →
  OrderedPartsStatement.{g,max (g+1) r,g} →
  ∀ {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : LocalGroup.{g}} [NonarchimedeanGroup L.identity.toSubgroup]
    {E : RationalRealization F L.identity.toSubgroup}
    {D : IndexTwo L.identity.toSubgroup} {C : D.TerminalData E.chart.Roots}
    {χ : L.X →* ℂˣ} {A X : SmoothRep.{0,g,max (g+1) r} ℂ L.X}
    (J : E.AssembledComparison C χ A X)
    (B : X.representation.IntertwiningMap X.representation)
    (R : A.representation.IntertwiningMap A.representation),
    OrderedSupportPieces.Tests (L := L) J B R → OrderedAssembled.Pieces (L := L) J B R

end Langlands.Endoscopy.CoTempered
