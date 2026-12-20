import Langlands.Covering.KazhdanPatterson.KPTraceSpinType

/-! # Compact orthogonality for the scalar spin trace -/

noncomputable section
namespace Langlands.KazhdanPatterson
open Finset MeasureTheory

/-- Number of even Clifford coordinates, the reciprocal mass of the squared trace. -/
def realSpinDegree (m : ℕ) : ℕ := Fintype.card (RealSpinIndex m)

theorem realSpinDegree_pos (m : ℕ) : 0 < realSpinDegree m := Fintype.card_pos

variable {m : ℕ}
local notation "Spin" => (RealCliffordSpin m)
local notation "b" => (realSpinBasis m)
local notation "τ" => (realSpinTrace m)

variable [MeasurableSpace (RealCliffordSpin m)] [BorelSpace (RealCliffordSpin m)]
  (ν : Measure (RealCliffordSpin m)) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant]

theorem integral_realSpinTrace_mul (x y : Spin) :
    (realSpinDegree m : ℝ) * (∫ s, τ (x * s) * τ (s⁻¹ * y) ∂ν) = τ (x * y) := by
  let F := fun s : Spin => τ (x * s) * τ (s⁻¹ * y)
  have hc : Continuous F := ((continuous_realSpinTrace m).comp (continuous_const.mul
    continuous_id)).mul ((continuous_realSpinTrace m).comp (continuous_inv.mul continuous_const))
  have hi (S : RealSpinIndex m) : Integrable (fun s => F (s * b S)) ν :=
    (hc.comp (continuous_id.mul continuous_const)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∑ S : RealSpinIndex m, ∫ s, F (s * b S) ∂ν := by
      simp only [integral_mul_right_eq_self F, sum_const, card_univ, nsmul_eq_mul]
      rfl
    _ = ∫ s, ∑ S : RealSpinIndex m, F (s * b S) ∂ν :=
      (integral_finsetSum _ fun S _ => hi S).symm
    _ = ∫ _ : Spin, τ (x * y) ∂ν := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      simpa only [F, mul_inv_rev, mul_assoc, mul_inv_cancel_left] using
        sum_realSpinTrace_basis m (x * s) (s⁻¹ * y)
    _ = _ := by simp

theorem integral_realSpinTrace_sq :
    (realSpinDegree m : ℝ) * (∫ s, τ s ^ 2 ∂ν) = 1 := by
  simpa only [sq, one_mul, mul_one, realSpinTrace_inv, realSpinTrace_one] using
    integral_realSpinTrace_mul ν 1 1

theorem IsSpinCoefficient.reproduce {H : Spin → ℂ} (h : IsSpinCoefficient H) (x : Spin) :
    (realSpinDegree m : ℝ) • (∫ s, τ (x * s) • H s⁻¹ ∂ν) = H x := by
  let F := fun (S : RealSpinIndex m) (s : Spin) => τ (x * s) * τ (s⁻¹ * b S)
  have hi (S : RealSpinIndex m) : Integrable (fun s => F S s • H (b S)⁻¹) ν := by
    have hc : Continuous (F S) := ((continuous_realSpinTrace m).comp (continuous_const.mul
      continuous_id)).mul ((continuous_realSpinTrace m).comp (continuous_inv.mul continuous_const))
    exact (hc.smul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (s : Spin) : τ (x * s) • H s⁻¹ = ∑ S : RealSpinIndex m, F S s • H (b S)⁻¹ := by
    rw [h s⁻¹, Finset.smul_sum]
    simp only [F, mul_smul]
  simp_rw [he]
  rw [integral_finsetSum _ (f := fun S s => F S s • H (b S)⁻¹) (fun S _ => hi S),
    Finset.smul_sum, h x]
  simp only [integral_smul_const, ← mul_smul, F, integral_realSpinTrace_mul]

end Langlands.KazhdanPatterson
