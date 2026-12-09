import Langlands.Global.RankinSelberg.ComplexCompactProfileFamily
import Langlands.Representation.Archimedean.UnitaryNormalizedPeaks
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCurve

/-!
# Approximation of unitary profiles by compact-finite profiles

Left convolution on `U(n)` with the central polynomial peaks of `UnitaryNormalizedPeaks`: it
produces compact-finite profiles, commutes with right derivatives along skew-Hermitian directions,
and converges uniformly to the identity.
-/

noncomputable section

open MeasureTheory Filter Topology
open scoped Matrix.Norms.Operator Manifold ContDiff Matrix

set_option autoImplicit false

-- The operator norm and the product topology on matrices agree definitionally, but resolving
-- the charts on `GL_n(ℂ)` needs reduction through the normed-ring instances.
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Archimedean
open Langlands.Archimedean.UnitaryFinitePolynomial
open Langlands.Archimedean.ComplexGramFormula (phaseUnit)
open Langlands.Archimedean.ComplexPrincipalSeriesExtension (phaseMatrix)
open Langlands.Global.RankinSelbergGlobal.ComplexCompactProfileFamily (IsCompactProfile)
open Langlands.NormalizedIntertwining.Archimedean (expCurve expCurve_mem_unitaryCompact
  rightDerivative_eq_deriv hasDerivAt_apply_mul_expCurve iteratedRightDerivative
  contMDiff_iteratedRightDerivative expCurve_zero)

variable {n : ℕ}

local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "M" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "G" n:max => Langlands.GeneralLinear n ℂ

/-! ## Compact-finite profiles -/

section Profile

variable [MeasurableSpace (U n)] [BorelSpace (U n)] (μ : Measure (U n)) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsInvInvariant]

/-- Left convolution with a polynomial kernel that is also a right average keeps the torus
covariance of a continuous profile and makes it compact-finite. -/
theorem isCompactProfile_leftConvolution {l : Fin n → ℤ} {N : ℕ} {w : C(U n, ℂ)}
    (hw : w ∈ continuousDegree n N)
    (hRight : ∀ (u : C(U n, ℂ)) (x : U n), leftConvolution μ w u x = ∫ k, w k * u (x * k) ∂μ)
    {Φ : C(U n, ℂ)}
    (hΦ : ∀ (a : Fin n → ℂˣ) (k : U n),
      Φ (phaseMatrix a * k) = (∏ i : Fin n, ((phaseUnit (a i) : ℂˣ) : ℂ) ^ l i) * Φ k) :
    IsCompactProfile l (leftConvolution μ w Φ) := by
  refine ⟨(leftConvolution μ w Φ).continuous, ?_, ?_⟩
  · have hdeg := mem_continuousDegree.mp (leftConvolution_mem_kernelDegree μ hw Φ)
    apply Submodule.finiteDimensional_of_le (S₂ := degreeLE n N)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact right_mem_degreeLE hdeg k
  · intro a k
    rw [hRight, hRight]
    have h (x : U n) : w x * Φ (phaseMatrix a * k * x) =
        (∏ i : Fin n, ((phaseUnit (a i) : ℂˣ) : ℂ) ^ l i) * (w x * Φ (k * x)) := by
      rw [mul_assoc, hΦ]
      ring
    simp_rw [h]
    exact integral_const_mul _ _

end Profile

/-! ## Right derivatives of left convolutions -/

/-- The unitary matrix `exp(tX)` for a skew-Hermitian `X`. -/
def unitaryExpCurve {X : M n} (hX : Xᴴ = -X) (t : ℝ) : U n :=
  ⟨((expCurve ℂ X t : G n) : M n), expCurve_mem_unitaryCompact hX t⟩

theorem toUnits_mul_unitaryExpCurve {X : M n} (hX : Xᴴ = -X) (t : ℝ) (κ : U n) :
    Unitary.toUnits (κ * unitaryExpCurve hX t) = Unitary.toUnits κ * expCurve ℂ X t :=
  Units.ext rfl

theorem exists_bound_unitary {H : G n → ℂ} (hH : Continuous H) :
    ∃ B : ℝ, ∀ k : U n, ‖H (Unitary.toUnits k)‖ ≤ B := by
  let h : C(U n, ℂ) := ⟨fun k => H (Unitary.toUnits k), hH.comp continuous_unitary_toUnits⟩
  exact ⟨‖h‖, fun k => h.norm_coe_le_norm k⟩

section Derivative

variable [MeasurableSpace (U n)] [BorelSpace (U n)] (μ : Measure (U n)) [IsFiniteMeasure μ]

/-- If `f` agrees on `U(n)` with the left convolution of `H` by `w`, then the right derivative
of `f` along a skew-Hermitian `X` agrees on `U(n)` with the left convolution of the right
derivative of `H`. -/
theorem rightDerivative_eq_integral {w : C(U n, ℂ)} {H f : G n → ℂ}
    (hH : ContMDiff (matrixModel ℂ n) 𝓘(ℝ, ℂ) ∞ H) (hf : ContMDiff (matrixModel ℂ n) 𝓘(ℝ, ℂ) ∞ f)
    (hfH : ∀ κ : U n, f (Unitary.toUnits κ) = ∫ k, w k * H (Unitary.toUnits (k⁻¹ * κ)) ∂μ)
    {X : M n} (hX : Xᴴ = -X) (κ : U n) :
    rightDerivative (matrixModel ℂ n) X f (Unitary.toUnits κ) =
      ∫ k, w k * rightDerivative (matrixModel ℂ n) X H (Unitary.toUnits (k⁻¹ * κ)) ∂μ := by
  rw [rightDerivative_eq_deriv hf]
  have hcurve : (fun t => f (Unitary.toUnits κ * expCurve ℂ X t)) =
      fun t => ∫ k, w k * H (Unitary.toUnits (k⁻¹ * κ) * expCurve ℂ X t) ∂μ := by
    funext t
    rw [← toUnits_mul_unitaryExpCurve hX, hfH]
    congr 1
    funext k
    rw [← toUnits_mul_unitaryExpCurve hX, mul_assoc]
  rw [hcurve]
  let R := rightDerivative (matrixModel ℂ n) X H
  have hR : ContMDiff (matrixModel ℂ n) 𝓘(ℝ, ℂ) ∞ R := contMDiff_rightDerivative hH X
  obtain ⟨B, hB⟩ := exists_bound_unitary hR.continuous
  have hcont (Φ : G n → ℂ) (hΦ : Continuous Φ) (t : ℝ) :
      Continuous (fun k : U n => w k * Φ (Unitary.toUnits (k⁻¹ * κ) * expCurve ℂ X t)) :=
    w.continuous.mul (hΦ.comp ((continuous_unitary_toUnits.comp
      (continuous_inv.mul continuous_const)).mul continuous_const))
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (F := fun t k => w k * H (Unitary.toUnits (k⁻¹ * κ) * expCurve ℂ X t))
    (F' := fun t k => w k * R (Unitary.toUnits (k⁻¹ * κ) * expCurve ℂ X t))
    (bound := fun _ => ‖w‖ * B) (s := Set.univ) Filter.univ_mem
    (Eventually.of_forall fun t => (hcont H hH.continuous t).aestronglyMeasurable)
    ((hcont H hH.continuous 0).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (hcont R hR.continuous 0).aestronglyMeasurable
    (ae_of_all _ fun k t _ => by
      rw [norm_mul, ← toUnits_mul_unitaryExpCurve hX]
      exact mul_le_mul (w.norm_coe_le_norm k) (hB _) (norm_nonneg _) (norm_nonneg _))
    (integrable_const _)
    (ae_of_all _ fun k t _ =>
      (hasDerivAt_apply_mul_expCurve hH (Unitary.toUnits (k⁻¹ * κ)) X t).const_mul (w k))
  rw [key.2.deriv]
  simp only [expCurve_zero, mul_one, R]

/-- The iterated form of `rightDerivative_eq_integral` for words of skew-Hermitian matrices. -/
theorem iteratedRightDerivative_eq_integral {w : C(U n, ℂ)} {H f : G n → ℂ}
    (hH : ContMDiff (matrixModel ℂ n) 𝓘(ℝ, ℂ) ∞ H) (hf : ContMDiff (matrixModel ℂ n) 𝓘(ℝ, ℂ) ∞ f)
    (hfH : ∀ κ : U n, f (Unitary.toUnits κ) = ∫ k, w k * H (Unitary.toUnits (k⁻¹ * κ)) ∂μ) :
    ∀ D : List (M n), (∀ X ∈ D, Xᴴ = -X) → ∀ κ : U n,
      iteratedRightDerivative ℂ D f (Unitary.toUnits κ) =
        ∫ k, w k * iteratedRightDerivative ℂ D H (Unitary.toUnits (k⁻¹ * κ)) ∂μ
  | [], _, κ => hfH κ
  | X :: D, hD, κ =>
    rightDerivative_eq_integral μ (contMDiff_iteratedRightDerivative hH D)
      (contMDiff_iteratedRightDerivative hf D)
      (iteratedRightDerivative_eq_integral hH hf hfH D
        (fun Y hY => hD Y (List.mem_cons_of_mem X hY)))
      (hD X List.mem_cons_self) κ

end Derivative

/-! ## Convergence to the identity -/

/-- Right differences of a continuous function on `U(n)` are uniformly small near the
identity. -/
theorem exists_delta_right_sub (u : C(U n, ℂ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x k : U n, ‖(k : M n) - 1‖ < δ → ‖u (x * k) - u x‖ < ε := by
  have hV : ∀ᶠ k in 𝓝 (1 : U n), ∀ x ∈ (Set.univ : Set (U n)), ‖u (x * k) - u x‖ < ε := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    have hc : Continuous (fun p : U n × U n => ‖u (p.2 * p.1) - u p.2‖) :=
      ((u.continuous.comp (continuous_snd.mul continuous_fst)).sub
        (u.continuous.comp continuous_snd)).norm
    have h0 : ‖u (x * 1) - u x‖ < ε := by simpa using hε
    exact (hc.tendsto ((1 : U n), x)).eventually (gt_mem_nhds h0)
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hV
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hV
  refine ⟨δ, hδ, fun x k hk => ?_⟩
  exact hball (by rw [dist_eq_norm]; exact hk) k rfl x (Set.mem_univ x)

section Approximation

variable [MeasurableSpace (U n)] [BorelSpace (U n)] (μ : Measure (U n)) [IsProbabilityMeasure μ]

/-- The loss under a normalized nonnegative convolution kernel, from a modulus of continuity of
the input and the first moment of the kernel. -/
theorem norm_leftConvolution_sub_le {w u : C(U n, ℂ)}
    (hPos : ∀ k : U n, 0 ≤ (w k).re ∧ w k = ((w k).re : ℂ))
    (hMass : (∫ k, (w k).re ∂μ) = 1)
    (hRight : ∀ x : U n, leftConvolution μ w u x = ∫ k, w k * u (x * k) ∂μ)
    {ε δ B : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hMom : (∫ k, ‖(k : M n) - 1‖ * (w k).re ∂μ) ≤ B)
    (hu : ∀ x k : U n, ‖(k : M n) - 1‖ < δ → ‖u (x * k) - u x‖ < ε) :
    ‖leftConvolution μ w u - u‖ ≤ ε + 2 * ‖u‖ / δ * B := by
  have hc : 0 ≤ 2 * ‖u‖ / δ := by positivity
  have hW : (∫ k, w k ∂μ) = 1 := by
    calc
      _ = ∫ k, ((w k).re : ℂ) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun k => (hPos k).2)
      _ = 1 := by rw [integral_complex_ofReal, hMass, Complex.ofReal_one]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  have hconst : (∫ k, w k * u x ∂μ) = u x := by rw [integral_mul_const, hW, one_mul]
  have hI : Integrable (fun k : U n => w k * u (x * k)) μ :=
    (w.continuous.mul (u.continuous.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI' : Integrable (fun k : U n => w k * u x) μ :=
    (w.continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdiff (k : U n) : ‖u (x * k) - u x‖ ≤ ε + 2 * ‖u‖ / δ * ‖(k : M n) - 1‖ := by
    by_cases hk : ‖(k : M n) - 1‖ < δ
    · exact (hu x k hk).le.trans (le_add_of_nonneg_right (mul_nonneg hc (norm_nonneg _)))
    · push Not at hk
      have h2 : ‖u (x * k) - u x‖ ≤ 2 * ‖u‖ := by
        calc
          _ ≤ ‖u (x * k)‖ + ‖u x‖ := norm_sub_le _ _
          _ ≤ ‖u‖ + ‖u‖ := add_le_add (u.norm_coe_le_norm _) (u.norm_coe_le_norm _)
          _ = _ := by ring
      have h3 : 2 * ‖u‖ ≤ 2 * ‖u‖ / δ * ‖(k : M n) - 1‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left hk (by positivity)
      linarith
  have hD (k : U n) : ‖w k * u (x * k) - w k * u x‖ ≤
      ε * (w k).re + 2 * ‖u‖ / δ * (‖(k : M n) - 1‖ * (w k).re) := by
    have hk := hPos k
    have hnorm : ‖w k‖ = (w k).re := by
      calc
        ‖w k‖ = ‖((w k).re : ℂ)‖ := congrArg norm hk.2
        _ = _ := by rw [Complex.norm_real, Real.norm_of_nonneg hk.1]
    rw [← mul_sub, norm_mul, hnorm]
    calc
      _ ≤ (w k).re * (ε + 2 * ‖u‖ / δ * ‖(k : M n) - 1‖) :=
        mul_le_mul_of_nonneg_left (hdiff k) hk.1
      _ = _ := by ring
  have hre : Continuous (fun k : U n => (w k).re) := Complex.continuous_re.comp w.continuous
  have hmomc : Continuous (fun k : U n => ‖(k : M n) - 1‖ * (w k).re) :=
    ((continuous_subtype_val.sub continuous_const).norm).mul hre
  have hIre : Integrable (fun k : U n => (w k).re) μ :=
    hre.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hImom : Integrable (fun k : U n => ‖(k : M n) - 1‖ * (w k).re) μ :=
    hmomc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ContinuousMap.sub_apply, hRight, ← hconst, ← integral_sub hI hI']
  calc
    _ ≤ ∫ k, ‖w k * u (x * k) - w k * u x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ k, (ε * (w k).re + 2 * ‖u‖ / δ * (‖(k : M n) - 1‖ * (w k).re)) ∂μ :=
      integral_mono (hI.sub hI').norm ((hIre.const_mul ε).add (hImom.const_mul _)) hD
    _ = ε * (∫ k, (w k).re ∂μ) + 2 * ‖u‖ / δ * ∫ k, ‖(k : M n) - 1‖ * (w k).re ∂μ := by
      rw [integral_add (hIre.const_mul ε) (hImom.const_mul _), integral_const_mul,
        integral_const_mul]
    _ ≤ _ := by
      rw [hMass, mul_one]
      linarith [mul_le_mul_of_nonneg_left hMom hc]

/-- Normalized nonnegative kernels with first moments `O(1/(t+1))` form an approximate
identity for left convolution, uniformly on `U(n)`. -/
theorem tendsto_leftConvolution {w : ℕ → C(U n, ℂ)} {C : ℝ} (hC : 0 ≤ C)
    (hPos : ∀ t k, 0 ≤ (w t k).re ∧ w t k = ((w t k).re : ℂ))
    (hMass : ∀ t, (∫ k, (w t k).re ∂μ) = 1)
    (hMom : ∀ t, (∫ k, ‖(k : M n) - 1‖ * (w t k).re ∂μ) ≤ C / ((t : ℝ) + 1))
    (hRight : ∀ t (u : C(U n, ℂ)) (x : U n),
      leftConvolution μ (w t) u x = ∫ k, w t k * u (x * k) ∂μ)
    (u : C(U n, ℂ)) :
    Tendsto (fun t => leftConvolution μ (w t) u) atTop (𝓝 u) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := exists_delta_right_sub u (half_pos hε)
  obtain ⟨T, hT⟩ := exists_nat_gt (2 * ‖u‖ / δ * C / (ε / 2))
  refine ⟨T, fun t ht => ?_⟩
  rw [dist_eq_norm]
  have ht' : (T : ℝ) ≤ t := by exact_mod_cast ht
  have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hbound := norm_leftConvolution_sub_le μ (hPos t) (hMass t) (hRight t u) (half_pos hε).le hδ
    (div_nonneg hC hpos.le) (hMom t) hu
  have hsmall : 2 * ‖u‖ / δ * (C / ((t : ℝ) + 1)) < ε / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hpos]
    rw [div_lt_iff₀ (half_pos hε)] at hT
    nlinarith
  linarith

end Approximation

end Langlands.KazhdanPatterson
