import Langlands.Representation.Archimedean.CompactSupportIntegratedAction
import Langlands.Representation.Unitary.CompactIsometricAverage
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Operator.Banach

/-! # A Hilbert realization of a continuous compact group action -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Archimedean

variable {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (π : K →* (E →L[ℂ] E)) (hπ : IsContinuousRepresentation π)

local notation "ν" => Langlands.Analysis.compactProbabilityHaar K

include hπ

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [CompleteSpace E] in
private theorem continuous_inverseOrbit (x : E) : Continuous (fun k : K => π k⁻¹ x) :=
  hπ.comp (continuous_inv.prodMk continuous_const)

omit [CompleteSpace E] in
private theorem memLp_inverseOrbit (x : E) : MemLp (fun k : K => π k⁻¹ x) 2 ν :=
  (continuous_inverseOrbit π hπ x).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private def compactOrbitLinear : E →ₗ[ℂ] Lp E 2 ν where
  toFun x := (memLp_inverseOrbit π hπ x).toLp (fun k => π k⁻¹ x)
  map_add' x y := by
    rw [← MemLp.toLp_add]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun k => map_add (π k⁻¹) x y
  map_smul' c x := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact Filter.Eventually.of_forall fun k => map_smul (π k⁻¹) c x

omit [CompleteSpace E] in
private theorem ae_compactOrbitLinear (x : E) :
    (compactOrbitLinear π hπ x : K → E) =ᵐ[ν] fun k => π k⁻¹ x :=
  MemLp.coeFn_toLp (memLp_inverseOrbit π hπ x)

omit [CompleteSpace E] in
private theorem norm_sq_compactOrbitLinear (x : E) :
    ‖compactOrbitLinear π hπ x‖ ^ 2 = ∫ k, ‖π k⁻¹ x‖ ^ 2 ∂ν := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
  have heq : (∫ k, inner ℂ (compactOrbitLinear π hπ x k) (compactOrbitLinear π hπ x k) ∂ν) =
      ∫ k, inner ℂ (π k⁻¹ x) (π k⁻¹ x) ∂ν := by
    apply integral_congr_ae
    filter_upwards [ae_compactOrbitLinear π hπ x] with k hk
    simp only [hk]
  rw [heq]
  rw [← integral_re (((continuous_inverseOrbit π hπ x).inner
    (continuous_inverseOrbit π hπ x)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  simp_rw [inner_self_eq_norm_sq]

/-- The continuous linear map sending a vector to its inverse orbit in the
Hilbert space of square integrable vector-valued functions on the compact group. -/
def compactOrbitL2 : E →L[ℂ] Lp E 2 ν := by
  refine (compactOrbitLinear π hπ).mkContinuousOfExistsBound ?_
  obtain ⟨B, hB, hπB⟩ := exists_nonneg_opNorm_bound_on_compact π hπ
    (S := univ) isCompact_univ
  refine ⟨B, fun x => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg x))).mp
  rw [norm_sq_compactOrbitLinear]
  calc
    _ ≤ ∫ _ : K, (B * ‖x‖) ^ 2 ∂ν := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall fun _ => sq_nonneg _
      · exact integrable_const _
      · filter_upwards with k
        gcongr
        exact (π k⁻¹).le_opNorm x |>.trans
          (mul_le_mul_of_nonneg_right (hπB _ (mem_univ _)) (norm_nonneg x))
    _ = _ := by simp

private theorem compactOrbitL2_norm_sq (x : E) :
    ‖compactOrbitL2 π hπ x‖ ^ 2 = ∫ k, ‖π k⁻¹ x‖ ^ 2 ∂ν := by
  unfold compactOrbitL2
  exact norm_sq_compactOrbitLinear π hπ x

/-- The inverse-orbit map has a closed range and carries the compact action to
an isometric action, by left invariance of Haar probability. -/
theorem exists_equiv_isometric_compactAction :
    ∃ (W : Submodule ℂ (Lp E 2 ν)), IsClosed (W : Set (Lp E 2 ν)) ∧
      ∃ e : E ≃L[ℂ] W, ∀ k x, ‖e (π k x)‖ = ‖e x‖ := by
  let T := compactOrbitL2 π hπ
  obtain ⟨B, hB, hπB⟩ := exists_nonneg_opNorm_bound_on_compact π hπ
    (S := univ) isCompact_univ
  have hanti : ∃ c : ℝ≥0, AntilipschitzWith c T :=
    antilipschitzWith_iff_exists_mul_le_norm.mpr ⟨(B + 1)⁻¹, by positivity, fun x => by
      apply (sq_le_sq₀ (by positivity) (norm_nonneg (T x))).mp
      change _ ≤ ‖compactOrbitL2 π hπ x‖ ^ 2
      rw [compactOrbitL2_norm_sq]
      calc
        _ = ∫ _ : K, ((B + 1)⁻¹ * ‖x‖) ^ 2 ∂ν := by simp
        _ ≤ _ := by
          apply integral_mono (integrable_const _)
            (((continuous_inverseOrbit π hπ x).norm.pow 2).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _))
          intro k
          change ((B + 1)⁻¹ * ‖x‖) ^ 2 ≤ ‖π k⁻¹ x‖ ^ 2
          apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr
          calc
            (B + 1)⁻¹ * ‖x‖ ≤ (B + 1)⁻¹ * ((B + 1) * ‖π k⁻¹ x‖) := by
              gcongr
              calc
                ‖x‖ = ‖π k (π k⁻¹ x)‖ := by
                  change ‖x‖ = ‖(π k * π k⁻¹) x‖
                  rw [← map_mul, mul_inv_cancel, map_one]
                  rfl
                _ ≤ ‖π k‖ * ‖π k⁻¹ x‖ := (π k).le_opNorm _
                _ ≤ (B + 1) * ‖π k⁻¹ x‖ :=
                  mul_le_mul_of_nonneg_right ((hπB k (mem_univ _)).trans (by linarith))
                    (norm_nonneg _)
            _ = ‖π k⁻¹ x‖ := inv_mul_cancel_left₀ (by positivity) _⟩
  obtain ⟨_, hanti⟩ := hanti
  have hclosed := hanti.isClosed_range T.uniformContinuous
  refine ⟨T.range, hclosed, T.equivRange hanti.injective hclosed, fun k x => ?_⟩
  change ‖T (π k x)‖ = ‖T x‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖compactOrbitL2 π hπ (π k x)‖ ^ 2 = ‖compactOrbitL2 π hπ x‖ ^ 2
  rw [compactOrbitL2_norm_sq, compactOrbitL2_norm_sq,
    ← integral_mul_left_eq_self (fun a : K => ‖π a⁻¹ x‖ ^ 2) k⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  change ‖π a⁻¹ (π k x)‖ ^ 2 = ‖π (k⁻¹ * a)⁻¹ x‖ ^ 2
  rw [mul_inv_rev, inv_inv, map_mul]
  rfl

end Langlands.Archimedean
