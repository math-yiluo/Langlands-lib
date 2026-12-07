import Langlands.Representation.Archimedean.HarishChandraRegularCharacter
import Langlands.Analysis.OperatorTraceFiniteCompression

/-! # A regular character for finite-dimensional Hilbert representations -/

noncomputable section

open MeasureTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open scoped ContDiff InnerProductSpace Manifold

set_option autoImplicit false

namespace Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation

variable {G : Type*} [Group G] [TopologicalSpace G] {K : Subgroup G}
  (π : IrreducibleUnitaryHilbertRepresentation G K)

/-- The pointwise trace character of a finite-dimensional Hilbert representation. -/
def finiteDimensionalCharacter [FiniteDimensional ℂ π.Space] (g : G) : ℂ :=
  operatorTrace (π.action g)

variable [FiniteDimensional ℂ π.Space]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [T2Space G] [SecondCountableTopology G] [ChartedSpace H G] [LieGroup I ∞ G]
  [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- In finite dimensions the pointwise operator trace represents the integrated character. -/
theorem isRegularCharacterFunction_finiteDimensionalCharacter :
    π.IsRegularCharacterFunction I μ π.finiteDimensionalCharacter := by
  unfold finiteDimensionalCharacter
  let b := stdOrthonormalBasis ℂ π.Space
  have htrace (g : G) : operatorTrace (π.action g) = ∑ i, ⟪b i, π.action g (b i)⟫_ℂ :=
    operatorTrace_eq_sum_diagonal b _
  have hc (v : π.Space) : Continuous (fun g : G => π.action g v) :=
    π.continuous_action.comp (continuous_id.prodMk continuous_const)
  have hcont : Continuous (fun g => operatorTrace (π.action g)) := by
    simp_rw [htrace]
    exact continuous_finsetSum _ (fun i _ => continuous_const.inner (hc (b i)))
  refine ⟨hcont.continuousOn, ?_, ?_⟩
  · intro z c hz g
    have hact : π.action ((z : G) * g) = c • π.action g := by
      ext v
      rw [map_mul]
      exact hz (π.action g v)
    change operatorTrace (π.action ((z : G) * g)) = c * operatorTrace (π.action g)
    rw [hact, operatorTrace_smul c _ (isTraceClass_of_finiteDimensional _)]
  · intro f
    have hf : Continuous (f : G → ℂ) := f.contMDiff.continuous
    have hcompact := f.hasCompactSupport
    refine ⟨(hf.mul hcont).integrable_of_hasCompactSupport hcompact.mul_right,
      isTraceClass_of_finiteDimensional _, ?_⟩
    rw [operatorTrace_eq_sum_diagonal b]
    simp_rw [htrace, Finset.mul_sum]
    have hi (i : Fin (Module.finrank ℂ π.Space)) :
        Integrable (fun g => (f : G → ℂ) g • π.action g (b i)) μ :=
      (hf.smul (hc (b i))).integrable_of_hasCompactSupport hcompact.smul_right
    have hinter (i : Fin (Module.finrank ℂ π.Space)) :
        ∫ g, (f : G → ℂ) g * ⟪b i, π.action g (b i)⟫_ℂ ∂μ =
          ⟪b i, π.integratedAction I μ f (b i)⟫_ℂ := by
      rw [integratedAction_apply (π := π) (I := I) (μ := μ) (f := f)]
      simpa only [innerSL_apply_apply, inner_smul_right] using
        (innerSL ℂ (b i)).integral_comp_comm (hi i)
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => (hinter i).symm
    · intro i _
      simpa only [Function.comp_apply, innerSL_apply_apply, inner_smul_right] using
        (innerSL ℂ (b i)).integrable_comp (hi i)

end Langlands.Archimedean.IrreducibleUnitaryHilbertRepresentation
