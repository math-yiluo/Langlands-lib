import Langlands.Endoscopy.CoTempered.InitialComponentTensor
import Langlands.Endoscopy.CoTempered.RationalExtensionLabels

/-! # Rational inputs for the comparison of assigned extensions -/

namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Aubert.Twisted ComponentEuler
open scoped CategoryTheory.MonObj
universe u v
attribute [local instance] LocalGroup.identity_locallyCompactSpace LocalGroup.identityHaar_isHaarMeasure
set_option maxHeartbeats 1200000

/-- The signed degree comparison applies to the labels of a rationally matched
extension system, with its prescribed split center ranks. -/
def InitialComponentInputStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : LocalGroup.{u}} [NonarchimedeanGroup L.identity.toSubgroup]
    {E : RationalRealization F L.identity.toSubgroup}
    {D : IndexTwo L.identity.toSubgroup} {C : D.TerminalData E.chart.Roots},
    E.Matches C.family → ∀ (Z : CenterRanks) {κ : Type} [Fintype κ] [LinearOrder κ]
    (e : κ ≃ E.chart.Roots) (I : L.ExtensionSystem.{u,max (u+1) v} κ (extensionData C Z e))
    (π : L.Irr.{u,max (u+1) v}), InitialComponentTensor.Input.{u,max (u+1) v} C I.models π Z

end Langlands.Endoscopy.CoTempered
