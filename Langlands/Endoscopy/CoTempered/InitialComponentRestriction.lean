import Langlands.Endoscopy.CoTempered.RationalInductionLabels

/-! # Multiplicities of individual full Levi labels under opposite Jacquet comparison -/

noncomputable section
open CategoryTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.Twisted Aubert.General ComponentEuler
open RationalRealization RationalRealization.OppositeChart
universe u v
attribute [local instance] LocalGroup.identity_locallyCompactSpace
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency.types false

/-- Compare every coefficient of the actual full Jacquet objects. The order of
standard and opposite parabolics depends on the position of the Levi. -/
def InitialComponentRestrictionStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : LocalGroup.{u}} [NonarchimedeanGroup L.X] [NonarchimedeanGroup L.identity.toSubgroup]
    {E : RationalRealization F L.identity.toSubgroup}
    {D : IndexTwo L.identity.toSubgroup} {C : D.TerminalData E.chart.Roots},
    E.Matches C.family → ∀ (Z : CenterRanks) {κ : Type} [Fintype κ] [LinearOrder κ]
      (e : κ ≃ E.chart.Roots) (I : L.ExtensionSystem.{u,max (u+1) v} κ (extensionData C Z e))
      {M : Subgroup L.X} [LocallyCompactSpace M] {R Q : IndexTwo.Parabolic L.identity M}
      (O : E.OppositeChart R Q) (π : L.Irr.{u,max (u+1) v}),
    let B := leviGroup L.identity M
    let J := jacquetFunctor.{u,max (u+1) v} R.dec R.closed
    let A := jacquetFunctor.{u,max (u+1) v} Q.dec Q.closed
    let X := L.model π
    let Y := L.model (I.models.dual π)
    (∀ (hM : M ≤ L.identity.toSubgroup) (τ : B.Irr.{u,max (u+1) v}) (n : ℕ),
      let U := (O.insideLevi hM).packetModels (L := B) (fun x => hM x.property)
      HasJordanHolderMultiplicity (J.obj X).obj (B.model τ).obj n ↔
        HasJordanHolderMultiplicity (A.obj Y).obj (B.model (U.dual τ)).obj n) ∧
    (∀ [LocallyCompactSpace (L.identity.toSubgroup.subgroupOf M)]
        [NonarchimedeanGroup (L.identity.toSubgroup.subgroupOf M)]
        (hε : D.ε ∈ M) {W : (D.levi M hε).TerminalData O.pairLevi.chart.Roots},
      O.pairLevi.Matches W.family → ∀ {κ' : Type} [Fintype κ'] [LinearOrder κ']
        (f : κ' ≃ O.pairLevi.chart.Roots) (S : B.ExtensionSystem.{u,max (u+1) v} κ'
          (extensionData (L := B) W (Z.levi C.action.a O.exterior) f))
        (τ : B.Irr.{u,max (u+1) v}) (n : ℕ),
      HasJordanHolderMultiplicity (A.obj X).obj (B.model τ).obj n ↔
        HasJordanHolderMultiplicity (J.obj Y).obj (B.model (S.models.dual τ)).obj n)

end Langlands.Endoscopy.CoTempered
