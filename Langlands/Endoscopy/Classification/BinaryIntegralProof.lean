import Langlands.Endoscopy.Classification.BinaryPrincipalTrace

/-! # The binary integral comparison -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open BinaryGL Filter _root_.Topology
open scoped Langlands.PadicField.CanonicalLocalField
universe u
attribute [local instance] glMeas glBorel LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- A single compact test realizes both the geometric and the spectral identities. -/
theorem binaryIntegral : BinaryIntegralStatement.{u} := by
  intro p hp F H D χ ha
  dsimp only
  intro μ hμ Q J
  obtain ⟨U, hu, hj, hχ⟩ := D.exists_level F J χ
  refine ⟨D.level F U, D.level_compact F hu, D.level_le F U, hj, ?_⟩
  filter_upwards [eventually_small hu] with t ht
  obtain ⟨f,hf,hi,hk⟩ := ht.exists_test (shell_open U t) (shell_compact hu t) (transferScalar F μ U t)
  exact ⟨f, regular_of_values F Q hu ht f hf hi, principal_trace F μ χ ha hu hχ ht hf hk⟩

end Langlands.Endoscopy.Classification
