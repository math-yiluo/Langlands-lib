import Langlands.Endoscopy.CoTempered.MixedChartedKeys

/-! # Key changes from charted GL rows -/

set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.MixedKeyRows
open Langlands.LocalFactor.CommonClosure MixedComparisonKeys
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances _root_.CategoryTheory.MonObj

universe u uc l t v k i g r o a m

/-- Realize the charted twisted distribution by a key change with the original row pair's
terminal sign. Only the two GL identifications need to be chosen again. -/
theorem chartedKeyChange : ChartedKeyChangeStatement.{u,uc,l,t,v,k,i,g,r,o,a,m} := by
  intro p _ F E σ hσ hc ψW c nn d X W _ _ K B D a b hg
    L₀ _ _ _ _ _ G₀ T₀ _ _ _ _ _ _ α Q E₀ S N M _ _ _ _ Kc P
  obtain ⟨R, hR⟩ := Kc.src P.src
  obtain ⟨R', hR'⟩ := Kc.tgt P.tgt
  let P' : RowPair σ hσ hc ψW c X D a b := { P with srcRow := R, tgtRow := R' }

  have hC : ∀ z, rowChange P'.srcRow P'.tgtRow (Kc.C'.e z) = Kc.C.e z := by
    intro z
    let := (fieldData F E).topology
    rw [← hR' z, ← hR z]
    change R.group (R'.group.symm (R'.group (Kc.coord z))) = R.group (Kc.coord z)
    rw [ContinuousMulEquiv.symm_apply_apply]
  have hRow : rowChange P'.srcRow P'.tgtRow = Kc.change := by
    refine ContinuousMulEquiv.ext fun w => ?_
    obtain ⟨z, rfl⟩ := Kc.C'.e.surjective w
    rw [hC z]
    change _ = Kc.C.e (Kc.C'.e.symm (Kc.C'.e z))
    rw [ContinuousMulEquiv.symm_apply_apply]

  let Y := P'.keyChangeOfMatchingData hg M Kc.C Kc.J Kc.C' Kc.J' Kc.uses Kc.uses' hC
    Kc.connects
  have hGL : Y.Y.changeGL = Kc.change := by
    rw [← hRow]
    exact transport_changeGL hc P'.degree P'.src.rep P'.src.finite P'.src.action
      P'.src.twists _ P'.terminal.choose_spec.choose_spec.1 P'.srcRow P'.tgtRow
  refine ⟨Y, fun f => (KeyChange.twisted_eq Y f).trans ?_⟩
  rw [hGL]
  rfl

end Langlands.Endoscopy.CoTempered.MixedKeyRows
