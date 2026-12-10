import Langlands.Representation.RealReductive.UnitaryProductBlockFactors

/-!
# A block orbital integral supported in one angular factor

When all other angle blocks vanish, their conjugates remain zero and
integration in those factors contributes their total masses.
-/

open Function Langlands.Shimura Matrix MeasureTheory Set Topology
open scoped Classical ContDiff Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

variable {ι : Type*} {n : ℕ} (a : ι → Fin n → ℂ) (p : ι → ℕ)

local notation "K" => UnitaryBlockIndex a
local notation "H" => UnitaryBlockFactor a p
local notation "M" b:max =>
  Matrix (Fin (unitaryClusterSize (a (b : K).1) b.2)) (Fin (unitaryClusterSize (a b.1) b.2)) ℂ

/-- Insert one matrix in the indicated block and put zero in every other block. -/
def unitarySingleBlockMatrix (b : K) : M b →ₗ[ℝ] UnitaryProductBlockMatrices a :=
  LinearMap.pi fun i => LinearMap.pi fun c =>
    (LinearMap.proj (⟨i, c⟩ : K)).comp (LinearMap.single ℝ (fun j : K => M j) b)

@[simp]
theorem unitarySingleBlockMatrix_same (b : K) (X : M b) :
    unitarySingleBlockMatrix a b X b.1 b.2 = X := by
  change (Pi.single b X : ∀ j : K, M j) b = X
  simp

@[simp]
theorem unitarySingleBlockMatrix_other (b j : K) (h : j ≠ b) (X : M b) :
    unitarySingleBlockMatrix a b X j.1 j.2 = 0 := by
  change (Pi.single b X : ∀ j : K, M j) j = 0
  simp [Pi.single_eq_of_ne h]

theorem unitarySingleBlockMatrix_injective (b : K) :
    Injective (unitarySingleBlockMatrix a b) := by
  intro X Y h
  have he : unitarySingleBlockMatrix a b X b.1 b.2 =
      unitarySingleBlockMatrix a b Y b.1 b.2 := congrFun (congrFun h b.1) b.2
  rwa [unitarySingleBlockMatrix_same, unitarySingleBlockMatrix_same] at he

variable [Fintype ι]

/-- Restriction to one block preserves smoothness and compact support. -/
theorem unitarySingleBlockMatrix_test (b : K)
    {F : UnitaryProductBlockMatrices a → ℂ} (hF : ContDiff ℝ ∞ F) (hF' : HasCompactSupport F) :
    ContDiff ℝ ∞ (F ∘ unitarySingleBlockMatrix a b) ∧
      HasCompactSupport (F ∘ unitarySingleBlockMatrix a b) := by
  let e := unitarySingleBlockMatrix a b
  exact ⟨hF.comp e.toContinuousLinearMap.contDiff,
    hF'.comp_isClosedEmbedding
      (e.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr
        (unitarySingleBlockMatrix_injective a b)))⟩

variable [mH : ∀ b : UnitaryBlockIndex a, MeasurableSpace (UnitaryBlockFactor a p b)]
  [bH : ∀ b : UnitaryBlockIndex a, BorelSpace (UnitaryBlockFactor a p b)]

/-- If the diagonal is zero outside a single block, the product orbital
integral is the single-factor integral times the masses of the other factors. -/
theorem unitaryBlockLieOrbitalIntegral_eq_singleBlock
    (μ : ∀ b : K, Measure (H b)) [∀ b, SigmaFinite (μ b)]
    (b : K) {F : UnitaryProductBlockMatrices a → ℂ} (hF : Continuous F)
    {x : UnitaryBlockAngles a} (hx : ∀ j : K, j ≠ b → x j.1 j.2 = 0) :
    unitaryBlockLieOrbitalIntegral a (unitaryBlockFactorProductMeasure a p μ) F x =
      (∏ j ∈ Finset.univ.erase b, μ j univ).toReal •
        ∫ g : H b, F (unitarySingleBlockMatrix a b
          ((g⁻¹).val.val * unitaryBlockAngleMatrices a x b.1 b.2 * g.val.val)) ∂μ b := by
  let f (g : H b) := F (unitarySingleBlockMatrix a b
    ((g⁻¹).val.val * unitaryBlockAngleMatrices a x b.1 b.2 * g.val.val))
  have hg : Continuous fun g : H b => g.val.val :=
    Units.continuous_val.comp continuous_subtype_val
  have hf : Continuous f := hF.comp ((unitarySingleBlockMatrix a b).continuous_of_finiteDimensional.comp
    (((hg.comp continuous_inv).mul continuous_const).mul hg))
  rw [unitaryBlockLieOrbitalIntegral_eq_factorProductIntegral]
  change _ = _ • ∫ g, f g ∂μ b
  rw [← integral_smul_measure, ← Measure.pi_map_eval, integral_map
    (measurable_pi_apply b).aemeasurable hf.measurable.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => congrArg F ?_)
  funext i c
  let j : K := ⟨i, c⟩
  change ((g j)⁻¹).val.val * unitaryBlockAngleMatrices a x j.1 j.2 * (g j).val.val =
    unitarySingleBlockMatrix a b (((g b)⁻¹).val.val *
      unitaryBlockAngleMatrices a x b.1 b.2 * (g b).val.val) j.1 j.2
  by_cases hj : j = b
  · subst b
    rw [unitarySingleBlockMatrix_same]
  · rw [unitarySingleBlockMatrix_other a b j hj]
    have hzero : unitaryBlockAngleMatrices a x j.1 j.2 = 0 := by
      simp [unitaryBlockAngleMatrices, hx j hj]
    rw [hzero, mul_zero, zero_mul]

end

end Langlands.RealReductive
