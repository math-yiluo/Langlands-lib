import Langlands.Endoscopy.CoTempered.OrderedPacketPositions
import Langlands.Endoscopy.CoTempered.OrderedDescent
import Langlands.Endoscopy.CoTempered.RationalExtensionImages

/-! # Ordered induction through the assembled Aubert functor -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.Twisted ComponentEuler

universe t v k i g r o a s
attribute [local instance] LocalGroup.identity_locallyCompactSpace LocalGroup.identityHaar_isHaarMeasure
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedAssembled
variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

/-- The connected intertwining pieces for the comparison on the entire induction.
The tempered map is tested once its invertibility has been established. -/
def Pieces {L : LocalGroup.{g}} [NonarchimedeanGroup L.identity.toSubgroup]
    {E : RationalRealization F L.identity.toSubgroup}
    {D : IndexTwo L.identity.toSubgroup} {C : D.TerminalData E.chart.Roots}
    {χ : L.X →* ℂˣ} {A X : SmoothRep.{0,g,max (g+1) r} ℂ L.X}
    (P : E.AssembledComparison C χ A X)
    (B : X.representation.IntertwiningMap X.representation)
    (R : A.representation.IntertwiningMap A.representation) : Prop :=
  ∀ h : Function.Bijective R,
    ∃ (H : Type g) (_ : Group H) (_ : TopologicalSpace H)
      (Q : ObjectProperty (SmoothRep.{0,g,max (g+1) r} ℂ H))
      (I : Q.FullSubcategory ⥤ (SmoothRep.finiteLengthProperty L.identity.toSubgroup).FullSubcategory)
      (_ : I.Additive) (_ : I.Linear ℂ),
      Nonempty (P.model I B R h).Ordinary ∨ Nonempty (P.model I B R h).Componentwise

variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K}
    {T : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}}
    {I : InfinitesimalData.{t,v,k,s} B.C} {x : Key K}
    (X : B.AubertRow I x) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)

/-- Use the same signed complex and center correction on all residual occurrences.
Only a single block calls for a comparison of operators. -/
def Comparisons (h : q.residual = Y.swap.original)
    (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
    [NonarchimedeanGroup (B.group x).identity.toSubgroup]
    {E : RationalRealization F (B.group x).identity.toSubgroup}
    {D : IndexTwo (B.group x).identity.toSubgroup} (C : D.TerminalData E.chart.Roots)
    (Z : CenterRanks) : Prop :=
  let e := OrderedImages.along (B := B)
    (B.unique ((B.group_eq X.swap.original).trans (B.group_eq x).symm))
  ∀ d : (B.packet q.residual).Occ,
    let b := (B.packet q.residual).toSupport d
    let c := (B.packet p.residual).toSupport (e₀ (residualEquiv X p Y q h d))
    ∃ P : E.AssembledComparison C (Z.correction D)
        (SmoothRep.pullback e (SmoothRep.of _ (R.adm q b).1)) (SmoothRep.of _ (R.adm p c).1),
      p.t = 1 → Pieces (L := B.group x) P (R.selfMap p p.flipAll c)
        (pullOperator e (R.selfMap q q.flipAll b))

end OrderedAssembled

/-- The prescribed dual labels and the full induction comparisons give both
the terminal terms and the matched inductions, including reflection descent. -/
def OrderedAssembledStatement : Prop :=
  OrderedPacketPositionsStatement.{t,v,k,i,g,r,o,a,g,g,g,g,s,g} →
  ∀ {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K}
    {T : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}}
    {I : InfinitesimalData.{t,v,k,s} B.C} {x : Key K}
    (X : B.AubertRow I x) (J : B.Duality) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)
    (h : q.residual = Y.swap.original) (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [NonarchimedeanGroup (B.group x).identity.toSubgroup]
    (E : RationalRealization F (B.group x).identity.toSubgroup)
    (D : IndexTwo (B.group x).identity.toSubgroup) (C : D.TerminalData E.chart.Roots)
    (Z : CenterRanks) {κ : Type} [Fintype κ] [LinearOrder κ] (e : κ ≃ E.chart.Roots)
    (U : (B.group x).ExtensionSystem.{g,max (g+1) r} κ (extensionData C Z e)),
    E.Matches C.family → U.models.dual = J.dual (B.P x).group →
    (∀ b, (B.packet p.residual).label (e₀ b) = (Y.packet J).label b) →
    (p.t = 1 → PacketCoordinates.Normalized R q) →
    OrderedAssembled.Comparisons X p Y q R h e₀ (E := E) C Z →
    OrderedTerminal.Terms.{t,v,k,i,g,max (g+1) r,o,g} X.swap D U.models ∧
      MatchedInductions.{t,v,k,i,g,max (g+1) r,o,a,s,g} X J p Y q R h

end Langlands.Endoscopy.CoTempered
