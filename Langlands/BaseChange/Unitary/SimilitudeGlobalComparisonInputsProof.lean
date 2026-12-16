import Langlands.BaseChange.Unitary.SimilitudeGlobalTestsOfBumps
import Langlands.BaseChange.Unitary.SimilitudeStabilizingBumpsProof
import Langlands.BaseChange.Unitary.SimilitudeAdelicNormFibreCountProof
import Langlands.BaseChange.Unitary.SimilitudeStableBaseChangeGeometricComparisonProof
import Langlands.BaseChange.Unitary.SimilitudeTraceComparisonProof

/-! # Global inputs for regular stable base change of unitary similitudes -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

/-- The global tests, adelic fibre count, geometric comparison and trace
comparison hold together for every global realization. -/
theorem similitudeGlobalComparisonInputs : SimilitudeGlobalComparisonInputs := by
  unfold SimilitudeGlobalComparisonInputs
  intros
  rename_i D
  have tests := similitudeStableBaseChangeGlobalTests_of_stabilizingBumps D
    (similitudeStabilizingBumps D)
  have count := similitudeAdelicNormFibreCount D
  have geom := similitudeStableBaseChangeGeometricComparison D
  exact ⟨tests, count, geom,
    similitudeStableBaseChangeTraceComparison_of_globalInputs D tests count geom⟩

end Langlands.BaseChange.Unitary
