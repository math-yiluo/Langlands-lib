import Langlands.BaseChange.Unitary.SimilitudeArchimedeanChartsAtLevels
import Langlands.BaseChange.Unitary.SimilitudeArchimedeanFiniteSpectra
import Langlands.BaseChange.Unitary.SimilitudeGlobalTestsOfBumpsStatement
import Langlands.BaseChange.Unitary.SimilitudeGlobalTraceInputsOfCutoff
import Langlands.BaseChange.Unitary.SimilitudeMatchingArchimedeanTests
import Langlands.BaseChange.Unitary.SimilitudeTraceNormalizations

/-! # Global similitude tests from the stabilizing bumps -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

open NumberField _root_.Algebra
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L

/-- The stabilizing local bump property implies the global tests theorem. -/
theorem similitudeStableBaseChangeGlobalTests_of_stabilizingBumps :
    SimilitudeGlobalTestsOfStabilizingBumps D := by
  intro hBumps
  let aReal := (IsTotallyReal.complexEmbedding_isReal
    (IsAlgClosed.lift : k →ₐ[ℚ] ℂ).toRingHom).embedding
  have hG : IsConnectedReductive G :=
    connectedReductive_similitude_of_signature D.basis D.involution aReal (D.definite aReal)
  have hH : IsConnectedReductive H := connectedReductive_unitWeil (L := L) G hG
  obtain ⟨d, d', σ, hHaar⟩ := similitudeTraceNormalizations D
  refine ⟨hBumps, d, d', σ, hHaar, ?_⟩
  intro S U W
  obtain ⟨a, ha, ha'⟩ := similitudeArchimedeanChartsAtLevels D S U W
  refine ⟨a, ha, ha', fun f φ awayFromPrescribed ⟨hFinite⟩ => ?_⟩
  refine ⟨similitudeArchimedeanTestReplacement D hG a ha ha' d f φ,
    similitudeArchimedeanFiniteSpectra D hG hH a ha ha' d d' σ f φ, ?_⟩
  intro _
  exact similitudeGlobalTraceInputsOfCutoff D d d' σ S U W f φ hFinite.retained.2.1 hFinite.cutoff

end Langlands.BaseChange.Unitary
