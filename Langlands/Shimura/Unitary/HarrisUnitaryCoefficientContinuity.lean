import Langlands.Shimura.Unitary.HarrisUnitaryCoefficientFactor

/-!
# Continuity of the Harris unitary coefficient action

The differential condition tests every curve with the prescribed entrywise
derivatives. Zero-tangent curves suffice to imply continuity of matrix
coefficients.
-/

noncomputable section

open Filter
open scoped Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}

set_option hygiene false in
local notation "G₀" => (harrisArchimedeanInvolution n I d).unitary

/-- The `(a,b)` entry of the real unitary matrix at index `i`. -/
def harrisUnitaryMatrixEntry (g : G₀) (i : I) (a b : Fin n) : ℂ :=
  (((g : (I → Matrix (Fin n) (Fin n) ℂ)ˣ) : I → Matrix (Fin n) (Fin n) ℂ) i) a b

theorem continuous_harrisUnitaryMatrixEntry (i : I) (a b : Fin n) :
    Continuous fun g : G₀ => harrisUnitaryMatrixEntry g i a b :=
  (continuous_apply b).comp ((continuous_apply a).comp
    ((continuous_apply i).comp (Units.continuous_val.comp continuous_subtype_val)))

private theorem hasDerivAt_zero_of_dist_le_sq {f : ℝ → ℂ}
    (h : ∀ t, t ≠ 0 → dist (f t) (f 0) ≤ t ^ 2) : HasDerivAt f 0 0 := by
  rw [hasDerivAt_iff_isLittleO]
  simp only [sub_zero, smul_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
  have hnorm : ‖t‖ < ε := by simpa only [Metric.mem_ball, dist_zero_right] using ht
  by_cases ht0 : t = 0
  · simp [ht0]
  · calc
      ‖f t - f 0‖ = dist (f t) (f 0) := (dist_eq_norm _ _).symm
      _ ≤ t ^ 2 := h t ht0
      _ = ‖t‖ * ‖t‖ := by rw [Real.norm_eq_abs, ← sq, sq_abs]
      _ ≤ ε * ‖t‖ := mul_le_mul_of_nonneg_right hnorm.le (norm_nonneg t)

variable [Fintype I] {W : Type*} [AddCommGroup W] [Module ℂ W]
  {ξK : Representation ℂ G₀ W} {ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W}

set_option maxHeartbeats 600000 in
private theorem IsHarrisUnitaryDifferential.continuousAt_matrixCoefficient_one
    (hξ : IsHarrisUnitaryDifferential ξK ξ) (w : W) (ℓ : W →ₗ[ℂ] ℂ) :
    ContinuousAt (fun g : G₀ => ℓ (ξK g w)) 1 := by
  classical
  let f (g : G₀) := ℓ (ξK g w)
  change ContinuousAt f 1
  by_contra hn
  simp only [Metric.continuousAt_iff', not_forall] at hn
  obtain ⟨ε, hε, hbad⟩ := hn
  have hfar : ∃ᶠ g : G₀ in 𝓝 1, ε ≤ dist (f g) (f 1) := by
    simpa only [Filter.Frequently, not_le] using hbad
  have hpick (t : ℝ) (ht : t ≠ 0) : ∃ g : G₀, ε ≤ dist (f g) (f 1) ∧
      ∀ i a b, dist (harrisUnitaryMatrixEntry g i a b)
        (harrisUnitaryMatrixEntry (1 : G₀) i a b) < t ^ 2 := by
    have hnear : ∀ᶠ g : G₀ in 𝓝 1, ∀ i a b,
        dist (harrisUnitaryMatrixEntry g i a b)
          (harrisUnitaryMatrixEntry (1 : G₀) i a b) < t ^ 2 := by
      refine Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun a =>
        Filter.eventually_all.mpr fun b => ?_
      exact Metric.continuousAt_iff'.mp
        (continuous_harrisUnitaryMatrixEntry (d := d) i a b).continuousAt
        _ (sq_pos_of_ne_zero ht)
    exact (hfar.and_eventually hnear).exists
  let γ (t : ℝ) : G₀ := if ht : t = 0 then 1 else Classical.choose (hpick t ht)
  have hγ0 : γ 0 = 1 := dite_eq_left rfl
  have hγ (t : ℝ) (ht : t ≠ 0) : ε ≤ dist (f (γ t)) (f 1) ∧
      ∀ i a b, dist (harrisUnitaryMatrixEntry (γ t) i a b)
        (harrisUnitaryMatrixEntry (1 : G₀) i a b) < t ^ 2 := by
    rw [show γ t = Classical.choose (hpick t ht) from dite_eq_right ht]
    exact Classical.choose_spec (hpick t ht)
  have htan : IsHarrisUnitaryTangent γ 0 := by
    refine ⟨hγ0, fun i a b => ?_⟩
    change HasDerivAt (fun t => harrisUnitaryMatrixEntry (γ t) i a b) 0 0
    apply hasDerivAt_zero_of_dist_le_sq
    intro t ht
    rw [hγ0]
    exact ((hγ t ht).2 i a b).le
  have hc : ContinuousAt (f ∘ γ) 0 := (hξ γ 0 htan w ℓ).continuousAt
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, dist (f (γ t)) (f 1) < ε := by
    simpa only [Function.comp_apply, hγ0] using Metric.continuousAt_iff'.mp hc ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.eventually_nhds_iff.mp hnear
  have ht : dist (δ / 2) 0 < δ := by rw [Real.dist_0_eq_abs, abs_of_pos (half_pos hδ)]; linarith
  exact (not_lt_of_ge (hγ (δ / 2) (half_pos hδ).ne').1) (hclose ht)

/-- Entrywise differentiation along curves implies continuity of every coefficient of `ξK`. -/
theorem IsHarrisUnitaryDifferential.continuous_matrixCoefficient
    (hξ : IsHarrisUnitaryDifferential ξK ξ) (w : W) (ℓ : W →ₗ[ℂ] ℂ) :
    Continuous fun g : G₀ => ℓ (ξK g w) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  let L : G₀ → G₀ := fun y => g⁻¹ * y
  let F : G₀ → ℂ := fun z => (ℓ.comp (ξK g)) (ξK z w)
  have hF : ContinuousAt F (L g) := by
    change ContinuousAt F (g⁻¹ * g)
    rw [inv_mul_cancel g]
    exact hξ.continuousAt_matrixCoefficient_one w (ℓ.comp (ξK g))
  have hL : Continuous L := continuous_const.mul continuous_id
  have heq : (fun y : G₀ => ℓ (ξK y w)) = F ∘ L := by
    funext y
    change ℓ (ξK y w) = ℓ (ξK g (ξK (g⁻¹ * y) w))
    have hmul := _root_.map_mul ξK g (g⁻¹ * y)
    rw [mul_inv_cancel_left g y] at hmul
    exact congrArg (fun A : Module.End ℂ W => ℓ (A w)) hmul
  rw [heq]
  exact hF.comp hL.continuousAt

/-- A coefficient subrepresentation of the complementary factors has continuous matrix
coefficients, by extending each linear functional to the ambient coefficient space. -/
theorem IsHarrisUnitaryDifferential.continuous_complementMatrixCoefficient
    (hξ : IsHarrisUnitaryDifferential ξK ξ)
    (M : Subrepresentation (harrisFactorComplementRep ξK))
    (ℓ : M.toSubmodule →ₗ[ℂ] ℂ) (w : M.toSubmodule) :
    Continuous fun c : harrisFactorComplement n d => ℓ (M.toRepresentation c w) := by
  obtain ⟨ℓ', hℓ'⟩ := ℓ.exists_extend
  have heq (c : harrisFactorComplement n d) :
      ℓ' (ξK c (w : W)) = ℓ (M.toRepresentation c w) :=
    LinearMap.congr_fun hℓ' (M.toRepresentation c w)
  exact ((hξ.continuous_matrixCoefficient (w : W) ℓ').comp continuous_subtype_val).congr heq

end Langlands.Shimura
