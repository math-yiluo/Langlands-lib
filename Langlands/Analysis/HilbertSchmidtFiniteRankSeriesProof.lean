import Langlands.Analysis.HilbertSchmidtFiniteRankSeriesStatement
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Proof of the Hilbert–Schmidt criterion for finite-rank series -/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Langlands.Analysis.OperatorIdeals

universe u v

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem sum_sq_norm_apply_le {κ : Type*} {b : κ → E} (hb : Orthonormal ℂ b)
    (s : Finset κ) (T : E →L[ℂ] E) [FiniteDimensional ℂ T.toLinearMap.range] :
    ∑ i ∈ s, ‖T (b i)‖ ^ 2 ≤ (Module.finrank ℂ T.toLinearMap.range : ℝ) * ‖T‖ ^ 2 := by
  let W := T.toLinearMap.range
  let T' : E →L[ℂ] W := T.codRestrict W fun x => ⟨x, rfl⟩
  let c := stdOrthonormalBasis ℂ W
  have hT' : ‖T'‖ ≤ ‖T‖ := T'.opNorm_le_bound (norm_nonneg T) fun x => T.le_opNorm x
  calc
    ∑ i ∈ s, ‖T (b i)‖ ^ 2 = ∑ i ∈ s, ∑ j, ‖⟪b i, T'.adjoint (c j)⟫_ℂ‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖T' (b i)‖ ^ 2 = _
      rw [← c.sum_sq_norm_inner_left]
      simp only [ContinuousLinearMap.adjoint_inner_right]
    _ = ∑ j, ∑ i ∈ s, ‖⟪b i, T'.adjoint (c j)⟫_ℂ‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ j, ‖T'.adjoint (c j)‖ ^ 2 :=
      Finset.sum_le_sum fun j _ => hb.sum_inner_products_le (T'.adjoint (c j))
    _ ≤ ∑ _ : Fin (Module.finrank ℂ W), ‖T‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      apply pow_le_pow_left₀ (norm_nonneg _) _ _
      calc
        ‖T'.adjoint (c j)‖ ≤ ‖T'.adjoint‖ * ‖c j‖ := T'.adjoint.le_opNorm _
        _ = ‖T'‖ := by rw [LinearIsometryEquiv.norm_map, c.orthonormal.norm_eq_one, mul_one]
        _ ≤ ‖T‖ := hT'
    _ = _ := by simp [W]

private def evaluateFinite {κ : Type*} (b : κ → E) (s : Finset κ) :
    (E →L[ℂ] E) →L[ℂ] PiLp 2 (fun _ : s => E) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : s => E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : s => ContinuousLinearMap.apply ℂ E (b i.val))

private theorem norm_evaluateFinite_le {κ : Type*} {b : κ → E} (hb : Orthonormal ℂ b)
    (s : Finset κ) (T : E →L[ℂ] E) [FiniteDimensional ℂ T.toLinearMap.range] :
    ‖evaluateFinite b s T‖ ≤ Real.sqrt (Module.finrank ℂ T.toLinearMap.range) * ‖T‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simpa [evaluateFinite, ← Finset.sum_attach s (fun i => ‖T (b i)‖ ^ 2)] using
    sum_sq_norm_apply_le hb s T

/-- Finite-rank series satisfying the rank-weighted norm bound are Hilbert–Schmidt. -/
theorem hilbertSchmidtFiniteRankSeries : HilbertSchmidtFiniteRankSeriesStatement.{u, v} := by
  intro E _ _ _ ι T A hT hbound hsum
  obtain ⟨κ, b, _⟩ := exists_hilbertBasis ℂ E
  let B := ∑' j, Real.sqrt (Module.finrank ℂ (T j).toLinearMap.range) * ‖T j‖
  refine ⟨κ, b, summable_of_sum_le (c := B ^ 2) (fun _ => sq_nonneg _) (fun s => ?_)⟩
  let L := evaluateFinite b s
  have hle j : ‖L (T j)‖ ≤ Real.sqrt (Module.finrank ℂ (T j).toLinearMap.range) * ‖T j‖ := by
    let : FiniteDimensional ℂ (T j).toLinearMap.range := hT j
    exact norm_evaluateFinite_le b.orthonormal s (T j)
  have hLs : Summable (fun j => ‖L (T j)‖) :=
    hbound.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  have hsumL : HasSum (fun j => L (T j)) (L A) := hsum.mapL L
  have hla : ‖L A‖ ≤ B := by
    rw [← hsumL.tsum_eq]
    exact (norm_tsum_le_tsum_norm hLs).trans (hLs.tsum_le_tsum hle hbound)
  calc
    ∑ i ∈ s, ‖A (b i)‖ ^ 2 = ‖L A‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [L, evaluateFinite, ← Finset.sum_attach s (fun i => ‖A (b i)‖ ^ 2)]
    _ ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hla _

end Langlands.Analysis.OperatorIdeals
