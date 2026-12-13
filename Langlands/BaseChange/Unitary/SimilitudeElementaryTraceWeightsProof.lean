import Langlands.BaseChange.Unitary.SimilitudeElementaryTraceWeightsAssembly
import Langlands.BaseChange.Unitary.PrincipalSeriesResidueDegrees

/-! # Elementary trace weights for unramified similitude groups -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- Labesse's elementary trace weights, for the two groups and all their standard Levis. -/
theorem unramifiedSimilitudeElementaryTraceWeights
    {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n) :
    UnramifiedSimilitudeElementaryTraceWeights D := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ r =>
    have h2 := IsUnit.mk0 (2 : F) two_ne_zero
    have h2' : IsUnit (2 : D.extension.L) := by
      simpa only [map_ofNat] using h2.map (algebraMap F D.extension.L)
    have hq := (LocalFieldData.ofInstances F).residueCardinality_gt_one
    exact ⟨D.base.elementaryTraceWeights_of_exists h2 _
      (D.base.exists_full_matrixRootData h2 hq D.baseEntryDegrees)
      (D.base.exists_levi_matrixRootData h2 hq D.baseEntryDegrees),
      D.upper.elementaryTraceWeights_of_exists h2' _
        (D.upper.exists_full_matrixRootData h2' hq D.upperEntryDegrees)
        (D.upper.exists_levi_matrixRootData h2' hq D.upperEntryDegrees)⟩

end Langlands.BaseChange.Unitary
