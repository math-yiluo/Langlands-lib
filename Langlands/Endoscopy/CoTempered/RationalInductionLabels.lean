import Langlands.Endoscopy.CoTempered.RationalMatchedMate
import Langlands.Endoscopy.CoTempered.RationalExtensionLabels
import Langlands.Endoscopy.CoTempered.RationalAubertDualIso

/-! # Opposite induction of assigned local Levi labels -/

noncomputable section
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
universe u v

namespace Langlands.Endoscopy.CoTempered.RationalRealization.OppositeChart
open Langlands.Endoscopy.Classification Aubert.General Aubert.Twisted Aubert.Twisted.IndexTwo ComponentEuler

variable {G : Type u} [Group G] [TopologicalSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    [NonarchimedeanGroup G] (K : OpenSubgroup G) (M : Subgroup G) [LocallyCompactSpace M]

/-- The local group on the full inducing Levi, with its component subgroup. -/
abbrev leviGroup : LocalGroup.{u} :=
  letI := borel M
  letI : BorelSpace M := ⟨rfl⟩
  { X := M
    haar := Measure.haar
    identity := ⟨K.toSubgroup.subgroupOf M, K.isOpen.preimage continuous_subtype_val⟩ }

variable {K M} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [LocallyCompactSpace G]
    [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup]
    {E : RationalRealization F K.toSubgroup} {R Q : IndexTwo.Parabolic K M}
    (P : E.OppositeChart R Q) {D : IndexTwo K.toSubgroup}
    {C : D.TerminalData E.chart.Roots} (m : E.Matches C.family)
    (Z : CenterRanks)

local notation "B" => leviGroup K M

/-- For a connected parabolic use the rational packet dual as the Levi label. -/
def insideLabel (hM : M ≤ K.toSubgroup) (π : (B).Irr.{u,max (u+1) v}) :
    E.AssembledComparison.{u,v} C (Z.correction D) (R.ind ((B).model π))
      (Q.ind ((B).model (((P.insideLevi hM).packetModels (L := B)
        (fun x => hM x.property)).dual π))) := by
  have hπ : ((B).model π).IsIrreducible := π.val.exists_eq.choose_spec.choose
  exact P.assembledCenterInside.{u,v} m hM (SmoothRep.hasFiniteLength_of_isIrreducible hπ)
    ((P.insideLevi hM).packetModelIso (L := B) (fun x => hM x.property) π) Z

variable [LocallyCompactSpace (K.toSubgroup.subgroupOf M)]
    [NonarchimedeanGroup (K.toSubgroup.subgroupOf M)]
    (hε : D.ε ∈ M) {W : (D.levi M hε).TerminalData P.pairLevi.chart.Roots}
    (l : P.pairLevi.Matches W.family) {κ : Type} [Fintype κ] [LinearOrder κ]
    (e : κ ≃ P.pairLevi.chart.Roots)
    (I : (leviGroup K M).ExtensionSystem.{u,max (u+1) v} κ
      (extensionData (L := leviGroup K M) W (Z.levi C.action.a P.exterior) e))

/-- For a Levi meeting the outside component use the actual extension system
on the Levi and induce the representative of its full dual label. -/
def matchedLabel (π : (B).Irr.{u,max (u+1) v}) :
    E.AssembledComparison.{u,v} C (Z.correction D) (Q.ind ((B).model π))
      (R.ind ((B).model (I.models.dual π))) := by
  let f := l.extensionLabel.{u,v} (L := B) (Z.levi C.action.a P.exterior) e I π
  have hπ : ((B).model π).IsIrreducible := π.val.exists_eq.choose_spec.choose
  let J := P.matchedCenter.{u,v} (A := (B).model π) (Y := I.models.sharp π) hε m l
    (SmoothRep.hasFiniteLength_of_isIrreducible hπ) Z f
  let t : I.models.sharp π ≅ (B).model (I.models.dual π) :=
    SmoothRep.mkIso (DualImages.assignedEquiv I.models π _ rfl)
  exact J.changeModels (Iso.refl _) ((normalizedInductionFunctor R.dec R.closed).mapIso t)

end Langlands.Endoscopy.CoTempered.RationalRealization.OppositeChart
