import Langlands.Representation.RealReductive.CasimirMultiplierDistributionLimit
import Langlands.Representation.RealReductive.KFiniteMultiplierLimitStatement
import Langlands.Representation.RealReductive.TraceCasimirFormProof
import Langlands.Representation.RealReductive.SphericalXiReflection
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-! # Casimir multipliers tending to the identity -/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory RealReductiveGroup
open scoped Manifold ContDiff _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The trace Casimir and its shifted wave kernels give simultaneous weak
approximation on K-finite densities and bi-K-finite tests. -/
theorem kFiniteMultiplierLimit (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] :
    KFiniteMultiplierLimitStatement.{u,v,w} R := by
  intro _
  obtain ⟨N, Y, s, hY, hs⟩ := R.exists_adapted_orthonormal_basis
  have hdag : ∀ a, R.dagger (Y a : 𝔸) = s a • (Y a : 𝔸) := fun a => by
    rcases hs a with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, one_smul]
      exact h2
    · rw [h1, neg_one_smul]
      exact R.mem_realKAlgebra.mp h2
  have hs2 : ∀ a, s a * s a = 1 := fun a => by
    rcases hs a with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> norm_num
  have hΩ := RealReductiveGroup.casimir_mem_envelopingCenter hY hdag hs2
  let B := R.traceCasimirForm
  have hB := B.isAdaptedBasis_of_lieTraceForm R.traceCasimirForm_form_apply hY hdag hs2
  refine ⟨B, N, Y, s, hB, hΩ, ?_⟩
  intro ν hν
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let := R.t2Space
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let μ := measureFromTop ν
  let : μ.IsHaarMeasure := isHaarMeasure_measureFromTop ν
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let : μ.IsMulRightInvariant := R.isMulRightInvariant_haar μ
  let : μ.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μ
  obtain ⟨α, hr, -, hα⟩ := CasimirMultiplier.exists_normalized_shrinkingProfiles 0
  refine ⟨B.casimirMultiplierDistributionAction μ, B.casimirMultiplierTestAction μ, α, ?_, ?_, ?_⟩
  · intro V _ ρ dπ hHC χ hχ p
    constructor
    · intro a T hT x y hy
      exact B.integrated_casimirMultiplierDistributionAction_of_character ν hB hΩ hHC hχ p a hT x y hy
    · intro f T T' hT hT' x
      exact B.integrated_casimirMultiplierTestAction_of_character ν hB hΩ hHC hχ p f hT hT' x
  · intro h hh a ha β hβ
    have ht := B.tendsto_integral_casimirMultiplierDistributionAction_mul μ α hr hα hh.1 a ha hβ
    simp only [μ, integral_measureFromTop] at ht
    exact ht
  · intro f β hβ
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    have ht := B.tendsto_integral_casimirMultiplierTestAction_mul μ α hr hα f hβ.continuous
    simp only [μ, integral_measureFromTop] at ht
    exact ht

end Langlands.RealReductive
