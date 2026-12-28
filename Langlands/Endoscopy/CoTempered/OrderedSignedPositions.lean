import Langlands.Endoscopy.CoTempered.OrderedSupportPieces
import Langlands.Endoscopy.CoTempered.RationalInductionLabels

/-! # Signed parabolic charts for the residual pairs -/

noncomputable section
open CategoryTheory
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.General Aubert.Twisted ComponentEuler
open OrderedConnected OrderedPositions OrderedPacketPositions RationalRealization
open RationalRealization.OppositeChart
universe t v k i g r o a s

attribute [local instance] LocalGroup.identity_locallyCompactSpace
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedSignedPositions

variable {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

section
variable {L : LocalGroup.{g}} [NonarchimedeanGroup L.X]
    {H M₁ M₂ : Type g} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group M₁] [TopologicalSpace M₁] [Group M₂] [TopologicalSpace M₂]
    {M : Subgroup L.X}

/-- Choose the same Levi on the two sides, with separate coordinates
on each packet induction. -/
structure Position (L : LocalGroup.{g}) [NonarchimedeanGroup L.X] (M : Subgroup L.X)
    (e : L.X ≃ₜ* H) (A : ParabolicModel H M₁) (B : ParabolicModel L.X M₂) where
  R : IndexTwo.Parabolic L.identity M
  Q : IndexTwo.Parabolic L.identity M
  m : M ≃ₜ* M₁
  n : M ≃ₜ* M₂
  source : OrderedSections.Chart A e R.dec R.closed m
  target : OrderedSections.Chart B (ContinuousMulEquiv.refl _) Q.dec Q.closed n

variable {e : L.X ≃ₜ* H} {A : ParabolicModel H M₁} {B : ParabolicModel L.X M₂}
    (P : Position L M e A B) {U : FinRep.{g,r} M₁} {V : FinRep.{g,r} M₂}

/-- Change from the two packet realizations to the assigned Levi models
and transport the resulting full comparison back. -/
def Position.compare [NonarchimedeanGroup L.identity.toSubgroup]
    {E : RationalRealization F L.identity.toSubgroup} {D : IndexTwo L.identity.toSubgroup}
    {C : D.TerminalData E.chart.Roots} {χ : L.X →* ℂˣ}
    {Y W : SmoothRep.{0,g,max (g+1) r} ℂ M}
    (J : E.AssembledComparison C χ (P.R.ind Y) (P.Q.ind W))
    (u : SmoothRep.pullback P.m U.obj ≅ Y) (w : SmoothRep.pullback P.n V.obj ≅ W)
    (b : OrderedSections.Comparison.{g,max (g+1) r} P.source)
    (c : OrderedSections.Comparison.{g,max (g+1) r} P.target) :
    E.AssembledComparison C χ (SmoothRep.pullback e (space A U)) (space B V) :=
  let a : SmoothRep.pullback e (space A U) ≅ P.R.ind (SmoothRep.pullback P.m U.obj) :=
    SmoothRep.mkIso (b.b U.obj)
  let x : space B V ≅ P.Q.ind (SmoothRep.pullback P.n V.obj) := SmoothRep.mkIso (c.b V.obj)
  J.changeModels (a ≪≫ (normalizedInductionFunctor P.R.dec P.R.closed).mapIso u)
    (x ≪≫ (normalizedInductionFunctor P.Q.dec P.Q.closed).mapIso w).symm

/-- Test a label comparison on the two given normalized operators. -/
def Position.Tests [NonarchimedeanGroup L.identity.toSubgroup]
    {E : RationalRealization F L.identity.toSubgroup} {D : IndexTwo L.identity.toSubgroup}
    {C : D.TerminalData E.chart.Roots} {χ : L.X →* ℂˣ}
    {Y W : SmoothRep.{0,g,max (g+1) r} ℂ M}
    (J : E.AssembledComparison C χ (P.R.ind Y) (P.Q.ind W))
    (u : SmoothRep.pullback P.m U.obj ≅ Y) (w : SmoothRep.pullback P.n V.obj ≅ W)
    {a : A.Lift} {c : B.Lift} (T : ParabolicModel.Operator U.obj.representation a)
    (T' : ParabolicModel.Operator V.obj.representation c) : Prop :=
  ∀ (b : OrderedSections.Comparison.{g,max (g+1) r} P.source)
    (b' : OrderedSections.Comparison.{g,max (g+1) r} P.target),
    OrderedSupportPieces.Tests (L := L) (P.compare (U := U) (V := V) J u w b b')
      T'.selfMap (pullOperator e T.selfMap)

end

variable {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K}
    {T : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}}
    {I : InfinitesimalData.{t,v,k,s} B.C} {x : Key K}
    (X : B.AubertRow I x) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)
    (h : q.residual = Y.swap.original) (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
    [NonarchimedeanGroup (B.group x).X] [NonarchimedeanGroup (B.group x).identity.toSubgroup]
    {E : RationalRealization F (B.group x).identity.toSubgroup}
    {D : IndexTwo (B.group x).identity.toSubgroup} {C : D.TerminalData E.chart.Roots}

local notation "L₀" => B.group x
local notation "e₁" => OrderedImages.along (B := B)
    (B.unique (Eq.trans (B.group_eq X.swap.original) (Eq.symm (B.group_eq x))))

/-- Identify the paired coefficients with a Levi label and its assigned
dual. Only one-block rows require the support tests. -/
def Assigned {M : Subgroup (L₀).X} [LocallyCompactSpace M]
    (P : Position L₀ M e₁ (R.model q) (R.model p))
    (N : (leviGroup (L₀).identity M).AubertModels.{g,max (g+1) r}) {χ : (L₀).X →* ℂˣ}
    (J : ∀ π : (leviGroup (L₀).identity M).Irr.{g,max (g+1) r},
      E.AssembledComparison C χ (P.R.ind ((leviGroup (L₀).identity M).model π))
        (P.Q.ind ((leviGroup (L₀).identity M).model (N.dual π)))) : Prop :=
  ∀ d : (B.packet q.residual).Occ,
    let y := (B.packet q.residual).toSupport d
    let c := (B.packet p.residual).toSupport (e₀ (residualEquiv X p Y q h d))
    let U := coefficient R q y
    let V := coefficient R p c
    let L := leviGroup (L₀).identity M
    ∃ (π : L.Irr.{g,max (g+1) r}) (u : SmoothRep.pullback P.m U.obj ≅ L.model π)
      (w : SmoothRep.pullback P.n V.obj ≅ L.model (N.dual π)),
      p.t = 1 → P.Tests (U := U) (V := V) (J π) u w
        (a := R.lift q q.flipAll.toWeyl) (c := R.lift p p.flipAll.toWeyl)
        (R.op q q.flipAll y) (R.op p p.flipAll c)

/-- A common parabolic position and either the connected Levi comparison
or the comparison for a Levi containing the chosen reflection. -/
def Paired (m : E.Matches C.family) (Z : CenterRanks) : Prop :=
  ∃ (M : Subgroup (L₀).X) (_ : LocallyCompactSpace M)
      (P : Position L₀ M e₁ (R.model q) (R.model p)),
    (∃ (O : E.OppositeChart P.R P.Q) (hM : M ≤ (L₀).identity.toSubgroup),
      Assigned X p Y q R h e₀ P ((O.insideLevi hM).packetModels
        (L := leviGroup (L₀).identity M) (fun x => hM x.property)) (O.insideLabel m Z hM)) ∨
    (∃ (_ : LocallyCompactSpace ((L₀).identity.toSubgroup.subgroupOf M))
        (_ : NonarchimedeanGroup ((L₀).identity.toSubgroup.subgroupOf M))
        (O : E.OppositeChart P.Q P.R) (hε : D.ε ∈ M)
        (W' : (D.levi M hε).TerminalData O.pairLevi.chart.Roots)
        (l : O.pairLevi.Matches W'.family) (κ : Type) (_ : Fintype κ) (_ : LinearOrder κ)
        (e : κ ≃ O.pairLevi.chart.Roots)
        (S : (leviGroup (L₀).identity M).ExtensionSystem.{g,max (g+1) r} κ
          (extensionData (L := leviGroup (L₀).identity M) W' (Z.levi C.action.a O.exterior) e)),
      Assigned X p Y q R h e₀ P S.models (O.matchedLabel m Z hε l e S))

end OrderedSignedPositions

/-- Supply the full assembled comparisons by changing the models of
the two opposite inductions at every paired residual occurrence. -/
def OrderedSignedPositionsStatement : Prop :=
  OrderedSectionsStatement.{g,max (g+1) r} → OrderedSupportPiecesStatement.{g,r} →
  OrderedSupportActionStatement.{g,r} → OrdinaryInductionStatement.{g,max (g+1) r,g} →
  OrderedPartsStatement.{g,max (g+1) r,g} →
  ∀ {W : Type t} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{t,v,k,i,g,max (g+1) r,o} K}
    {T : B.Transfers.{t,v,k,i,g,max (g+1) r,o,a}}
    {I : InfinitesimalData.{t,v,k,s} B.C} {x : Key K}
    (X : B.AubertRow I x) (p : B.Presentation x)
    (Y : B.AubertRow I p.residual) (q : B.Presentation X.swap.original) (R : T.Operators)
    (h : q.residual = Y.swap.original) (e₀ : Y.swap.old.Occ ≃ (B.packet p.residual).Occ)
    {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [NonarchimedeanGroup (B.group x).X] [NonarchimedeanGroup (B.group x).identity.toSubgroup]
    {E : RationalRealization F (B.group x).identity.toSubgroup}
    {D : IndexTwo (B.group x).identity.toSubgroup} {C : D.TerminalData E.chart.Roots}
    (m : E.Matches C.family) (Z : CenterRanks),
    OrderedSignedPositions.Paired X p Y q R h e₀ m Z →
      OrderedAssembled.Comparisons X p Y q R h e₀ (E := E) C Z

end Langlands.Endoscopy.CoTempered
