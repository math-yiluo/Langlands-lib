import Langlands.Endoscopy.LieKernel.SplitMatrixEvaluationProof
import Langlands.Endoscopy.LieKernel.ExistenceProof
import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof

/-! # Split regular pairs in the Lie algebra of GL₂: proof -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open SplitMatrix
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

attribute [local instance] locallyOfFiniteType_G2

/-- Every ambient Haar measure admits a trace-pairing kernel on GL₂.
On split regular diagonal pairs every such kernel gives the two Weyl phases. -/
theorem splitMatrixTest : SplitMatrixTestStatement.{u} := by
  intro F _ _ _ _ _ ψ G m diag tracePair
  have hG : IsConnectedReductive G := isConnectedReductive_generalLinear F (Fin 2)
  refine ⟨fun dg => ?_, splitMatrixEvaluation ψ⟩
  obtain ⟨-, hm⟩ := orbitMeasures G hG ψ tracePairing
  obtain ⟨meas, hcoh, -⟩ := hm dg
  obtain ⟨k, hk, -⟩ := kernelExistence G hG ψ tracePairing dg meas hcoh
  exact ⟨Kernel.mk tracePairing dg meas k, rfl, hk, fun X Y => tracePairing_form X Y⟩

end Langlands.Endoscopy.LieKernel
