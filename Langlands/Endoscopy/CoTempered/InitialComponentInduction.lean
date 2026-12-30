import Langlands.Endoscopy.CoTempered.RationalInductionLabels
import Langlands.Representation.Aubert.General.UnramifiedInducedK0Comparison

/-! # Induction counts for index-two parabolic charts -/

noncomputable section
open CategoryTheory
open scoped NNReal CategoryTheory.MonObj
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.Twisted Aubert.General ComponentEuler
open RationalRealization RationalRealization.OppositeChart Plancherel MeasureTheory
universe u v
attribute [local instance] LocalGroup.identity_locallyCompactSpace
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency.types false

namespace InitialComponentInduction
variable {L : LocalGroup.{u}} [NonarchimedeanGroup L.X] {M : Subgroup L.X}
    (R Q : IndexTwo.Parabolic L.identity M)

/-- Use equivalences of actual normalized inductions on a dense family of twists.
The family can avoid the trivial twist. -/
def Generic (X : SmoothRep.{0,u,max (u+1) v} ℂ M) : Prop :=
  ∃ (J : Type u) (ν : J → (M →* ℝ≥0ˣ)), (∀ j, Continuous (ν j)) ∧
    Dense {χ : unramifiedCharacters ν |
      let A := X.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν χ)
      Nonempty (R.ind A ≅ Q.ind A)}

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [NonarchimedeanGroup L.identity.toSubgroup]
    {E : RationalRealization F L.identity.toSubgroup}
    {D : IndexTwo L.identity.toSubgroup} (C : D.TerminalData E.chart.Roots)
    [LocallyCompactSpace M]

/-- Match the two coefficient representations with models on the full Levi.
The side to deform depends on the position of the component representative. -/
def Position (O : E.OppositeChart R Q) (Z : CenterRanks)
    (X Y : SmoothRep.{0,u,max (u+1) v} ℂ M) : Prop :=
  let B := leviGroup L.identity M
  ∃ π : B.Irr.{u,max (u+1) v}, Nonempty (X ≅ B.model π) ∧
    ((∃ hM : M ≤ L.identity.toSubgroup,
      Nonempty (B.model (((O.insideLevi hM).packetModels (L := B)
        (fun x => hM x.property)).dual π) ≅ Y) ∧ Generic.{u,v} R Q Y) ∨
     (∃ (_ : LocallyCompactSpace (L.identity.toSubgroup.subgroupOf M))
         (_ : NonarchimedeanGroup (L.identity.toSubgroup.subgroupOf M))
         (hε : D.ε ∈ M) (W : (D.levi M hε).TerminalData O.pairLevi.chart.Roots)
         (_ : O.pairLevi.Matches W.family) (κ : Type) (_ : Fintype κ) (_ : LinearOrder κ)
         (e : κ ≃ O.pairLevi.chart.Roots)
         (S : B.ExtensionSystem.{u,max (u+1) v} κ
           (extensionData (L := B) W (Z.levi C.action.a O.exterior) e)),
       Nonempty (B.model (S.models.dual π) ≅ Y) ∧ Generic.{u,v} R Q X))
end InitialComponentInduction
open InitialComponentInduction

/-- In both positions the multiplicity comparison uses the same standard parabolic. -/
def InitialComponentInductionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : LocalGroup.{u}} [NonarchimedeanGroup L.X] [NonarchimedeanGroup L.identity.toSubgroup]
    [L.haar.Regular] {E : RationalRealization F L.identity.toSubgroup}
    {D : IndexTwo L.identity.toSubgroup} {C : D.TerminalData E.chart.Roots},
    E.Matches C.family → ∀ (Z : CenterRanks) {κ : Type} [Fintype κ] [LinearOrder κ]
      (e : κ ≃ E.chart.Roots) (I : L.ExtensionSystem.{u,max (u+1) v} κ (extensionData C Z e))
      {M : Subgroup L.X} [LocallyCompactSpace M] (R Q : IndexTwo.Parabolic L.identity M)
      [CompactSpace (Induction.LeftQuotient R.P)] [CompactSpace (Induction.LeftQuotient Q.P)]
      (O : E.OppositeChart R Q), IsClosed (R.P : Set L.X) → IsClosed (Q.P : Set L.X) →
      Continuous R.dec.projection → Continuous Q.dec.projection →
      ∀ (X Y : SmoothRep.{0,u,max (u+1) v} ℂ M), Position.{u,v} R Q C O Z X Y →
        ∀ π n, HasJordanHolderMultiplicity (R.ind X).obj (L.model π).obj n ↔
          HasJordanHolderMultiplicity (R.ind Y).obj (L.model (I.models.dual π)).obj n

end Langlands.Endoscopy.CoTempered
