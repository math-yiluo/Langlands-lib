import Langlands.Representation.Archimedean.SmoothVectors
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.RepresentationTheory.Basic

/-!
# Intertwiners from compact character integrals

Averaging the rank-one map `w ↦ ℓ(w) • x` between two representations of a compact group
gives an intertwiner. Summing the averages on dual basis coordinates gives the
character integral. See `CompactCharacterIntertwiner.md`.
-/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.Archimedean

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K] (ν : Measure K) [IsFiniteMeasure ν]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  (σ : K →* (E →L[ℂ] E)) (hσ : IsContinuousRepresentation σ)
  {W : Type*} [AddCommGroup W] [Module ℂ W] (τ : Representation ℂ K W)
  (hτ : ∀ (ℓ : W →ₗ[ℂ] ℂ) (w : W), Continuous fun k : K => ℓ (τ k w))

omit [CompleteSpace E] in
include hσ hτ in
private theorem integrable_characterIntertwiner (ℓ : W →ₗ[ℂ] ℂ) (x : E) (w : W) :
    Integrable (fun k : K => ℓ (τ k⁻¹ w) • σ k x) ν := by
  have h : Continuous (fun k : K => ℓ (τ k⁻¹ w) • σ k x) :=
    ((hτ ℓ w).comp continuous_inv).smul (hσ.comp (continuous_id.prodMk continuous_const))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The average of the rank-one map `w ↦ ℓ(w) • x` for the actions `τ` and `σ`. -/
def compactCharacterIntertwiner (ℓ : W →ₗ[ℂ] ℂ) (x : E) : W →ₗ[ℂ] E where
  toFun w := ∫ k, ℓ (τ k⁻¹ w) • σ k x ∂ν
  map_add' w w' := by
    simp only [map_add, add_smul]
    exact integral_add (integrable_characterIntertwiner ν σ hσ τ hτ ℓ x w)
      (integrable_characterIntertwiner ν σ hσ τ hτ ℓ x w')
  map_smul' c w := by
    simp only [map_smul, smul_assoc, integral_smul, RingHom.id_apply]

variable [ν.IsMulLeftInvariant]

/-- Left invariance of the measure makes the rank-one average an intertwiner. -/
theorem compactCharacterIntertwiner_apply_action (ℓ : W →ₗ[ℂ] ℂ) (x : E) (k : K) (w : W) :
    compactCharacterIntertwiner ν σ hσ τ hτ ℓ x (τ k w) =
      σ k (compactCharacterIntertwiner ν σ hσ τ hτ ℓ x w) := by
  change (∫ c, ℓ (τ c⁻¹ (τ k w)) • σ c x ∂ν) =
    σ k (∫ c, ℓ (τ c⁻¹ w) • σ c x ∂ν)
  rw [← (σ k).integral_comp_comm (integrable_characterIntertwiner ν σ hσ τ hτ ℓ x w)]
  let F (c : K) : E := ℓ (τ c⁻¹ (τ k w)) • σ c x
  calc
    (∫ c, F c ∂ν) = ∫ c, F (k * c) ∂ν := (integral_mul_left_eq_self F k).symm
    _ = ∫ c, σ k (ℓ (τ c⁻¹ w) • σ c x) ∂ν := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)
      have h : τ (k * c)⁻¹ (τ k w) = τ c⁻¹ w := by
        calc
          τ (k * c)⁻¹ (τ k w) = τ ((k * c)⁻¹ * k) w := by
            rw [map_mul]
            rfl
          _ = τ c⁻¹ w := by rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      simp only [F, h, map_smul, map_mul, mul_apply_eq_comp]

omit [ν.IsMulLeftInvariant] [CompleteSpace E] in
/-- The integral weighted by `tr τ(k⁻¹)` is a sum of the averaged intertwiners
evaluated at basis vectors. -/
theorem sum_compactCharacterIntertwiner {J : Type*} [Fintype J] [DecidableEq J]
    (b : Module.Basis J ℂ W) (x : E) :
    (∑ i, compactCharacterIntertwiner ν σ hσ τ hτ (b.coord i) x (b i)) =
      ∫ k, LinearMap.trace ℂ W (τ k⁻¹) • σ k x ∂ν := by
  change (∑ i, ∫ k, b.coord i (τ k⁻¹ (b i)) • σ k x ∂ν) = _
  rw [← integral_finsetSum _ fun i _ =>
    integrable_characterIntertwiner ν σ hσ τ hτ (b.coord i) x (b i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
  change (∑ i, b.coord i (τ k⁻¹ (b i)) • σ k x) = LinearMap.trace ℂ W (τ k⁻¹) • σ k x
  rw [LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply,
    Finset.sum_smul]

include hσ hτ in
/-- If applying an operator commuting with the compact group to the inverse-character integral
gives a nonzero vector, the range of the operator contains the image of a nonzero intertwiner. -/
theorem exists_intertwiner_of_compactCharacterIntegral [FiniteDimensional ℂ W]
    (Y : E →L[ℂ] E) (hY : ∀ (k : K) (x : E), Y (σ k x) = σ k (Y x))
    (x : E) (hx : Y (∫ k, LinearMap.trace ℂ W (τ k⁻¹) • σ k x ∂ν) ≠ 0) :
    ∃ T : W →ₗ[ℂ] E, T ≠ 0 ∧ (∀ k w, T (τ k w) = σ k (T w)) ∧
      LinearMap.range T ≤ LinearMap.range Y.toLinearMap := by
  classical
  let b := Module.finBasis ℂ W
  let T i := compactCharacterIntertwiner ν σ hσ τ hτ (b.coord i) x
  obtain ⟨i, hi⟩ : ∃ i, Y (T i (b i)) ≠ 0 := by
    by_contra! h
    apply hx
    rw [← sum_compactCharacterIntertwiner ν σ hσ τ hτ b x, map_sum]
    exact Finset.sum_eq_zero fun i _ => h i
  refine ⟨Y.toLinearMap.comp (T i), ?_, fun k w => ?_, LinearMap.range_comp_le_range _ _⟩
  · intro h
    exact hi (LinearMap.congr_fun h (b i))
  · exact (congrArg Y (compactCharacterIntertwiner_apply_action ν σ hσ τ hτ (b.coord i) x k w)).trans
      (hY k (T i w))

end Langlands.Archimedean
