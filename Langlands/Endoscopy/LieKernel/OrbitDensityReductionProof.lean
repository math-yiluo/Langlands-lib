import Langlands.Endoscopy.LieKernel.OrbitDensityReduction
import Langlands.Endoscopy.LieKernel.FourierProof

/-! # The density of one regular orbit from its regular part, bound and extension: the proof -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.OrbitDensityReduction

open MeasureTheory Filter
open scoped _root_.Topology

section Abstract

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

/-- A function that is locally constant at the points of an open set of full measure is
almost everywhere strongly measurable: it is continuous on that set. -/
theorem aestronglyMeasurable_of_eventually_const [SecondCountableTopology X] {μ : Measure X}
    {R : Set X} (hR : IsOpen R) (hae : ∀ᵐ z ∂μ, z ∈ R) {θ : X → ℂ}
    (hc : ∀ z ∈ R, ∀ᶠ y in 𝓝 z, θ y = θ z) : AEStronglyMeasurable θ μ := by
  have hcont : ContinuousOn θ R := continuousOn_of_forall_continuousAt fun z hz =>
    continuousAt_const.congr ((hc z hz).mono fun y hy => hy.symm)
  have h := hcont.aestronglyMeasurable (μ := μ) hR.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem hae] at h

omit [OpensMeasurableSpace X] in
/-- An almost everywhere strongly measurable function dominated near every point by a
function integrable there is locally integrable. -/
theorem locallyIntegrable_of_dominated {μ : Measure X} {θ : X → ℂ}
    (hm : AEStronglyMeasurable θ μ)
    (hb : ∀ z, ∃ C ∈ 𝓝 z, MeasurableSet C ∧
      ∃ w : X → ℝ, IntegrableOn w C μ ∧ ∀ y ∈ C, ‖θ y‖ ≤ w y) :
    LocallyIntegrable θ μ := by
  intro z
  obtain ⟨C, hC, hCm, w, hw, hθw⟩ := hb z
  exact ⟨C, hC, hw.mono' hm.restrict ((ae_restrict_iff' hCm).mpr (Eventually.of_forall hθw))⟩

end Abstract

section Kernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

/-- **Reduction for one regular orbit.** The invariant locally constant density of the
regular part, its logarithmic discriminant bound, the local integrability of logarithmic
powers of the inverse half-discriminant, and the extension of a locally integrable density
across the singular set give all the properties of `OrbitDensityStatement`. -/
theorem orbitDensityReduction : OrbitDensityReductionStatement.{u} := by
  intro hR hB hE hL hD F _ _ _ _ _ G _ _ hG ψ P hc x hx
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := t2Space_of_finiteDimensional F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have : P.dx.IsAddHaarMeasure := (FourierProof.testFourier G ψ P).1
  obtain ⟨hRo, hRae, -⟩ := hL G hG
  obtain ⟨θ, hθ0, hθc, hθinv, hθrep⟩ := hR G hG ψ P hc x hx
  have hbd := hB G hG ψ P hc x hx θ hθc hθrep
  have hm : AEStronglyMeasurable θ P.dx :=
    aestronglyMeasurable_of_eventually_const hRo (hRae P.dx inferInstance) hθc
  have hli : LocallyIntegrable θ P.dx := by
    refine locallyIntegrable_of_dominated hm fun z => ?_
    obtain ⟨C, hCc, hCz⟩ := exists_compact_mem_nhds z
    obtain ⟨c, n, hc0, hcb⟩ := hbd C hCc
    obtain ⟨hDi, -⟩ := hD G hG n
    have hint := (hDi P.dx inferInstance C hCc).const_mul c
    refine ⟨C, hCz, hCc.isClosed.measurableSet, _, hint, fun y hy => ?_⟩
    by_cases hyr : Regular G y
    · have hpos : 0 < lieDiscriminantFactor F y :=
        Real.sqrt_pos.mpr (AbsoluteValue.pos _ (show lieDiscriminant F y ≠ 0 from hyr.1))
      simp only [hyr, ↓reduceIte]
      rw [mul_div_assoc', le_div_iff₀ hpos]
      linarith [hcb y hy hyr]
    · simp only [hθ0 y hyr, hyr, ↓reduceIte, norm_zero, zero_div, mul_zero, le_refl]
  have hglob := hE G hG ψ P hc x hx θ hli hθrep
  refine ⟨θ, hθ0, hθc, hθinv, fun f => ⟨?_, hglob f⟩, hbd⟩
  exact hli.integrable_smul_left_of_hasCompactSupport (SchwartzBruhat.continuous f)
    (SchwartzBruhat.hasCompactSupport f)

end Kernel

end Langlands.Endoscopy.LieKernel.OrbitDensityReduction
