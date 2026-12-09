import Langlands.Representation.Archimedean.CompactUnitaryRankOneAverage
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compact covariant tests for section-valued convolution

Averaging a continuous test against the compact inducing action makes it
covariant and preserves its integrated pairing with covariant sections.
For the test obtained by translating the scalar component of a section,
the value at the identity gives the cross rank-one Schur average.
-/

namespace Langlands.Archimedean

open MeasureTheory

noncomputable section

variable {K M V : Type*}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [SecondCountableTopology K]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (i : M →* K) (hi : Continuous i) (σ : M →* (V →L[ℂ] V))
  (hσ : IsContinuousRepresentation σ) (η : Measure M) [IsProbabilityMeasure η]

include hi hσ in
omit [CompactSpace K] [SecondCountableTopology K] [IsTopologicalGroup M]
  [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [CompleteSpace V] in
private theorem continuous_covariantIntegrand (v : C(K, V)) :
    Continuous (fun z : K × M => σ z.2 (v (z.1 * i z.2))) :=
  hσ.comp (continuous_snd.prodMk (v.continuous.comp
    (continuous_fst.mul (hi.comp continuous_snd))))

include hi hσ in
omit [CompactSpace K] [SecondCountableTopology K] [IsTopologicalGroup M]
  [SecondCountableTopology M] [CompleteSpace V] in
private theorem integrable_covariantIntegrand (v : C(K, V)) (k : K) :
    Integrable (fun m => σ m (v (k * i m))) η :=
  ((continuous_covariantIntegrand i hi σ hσ v).comp
    (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- The average of a continuous compact test along the inducing subgroup,
with the representation action that yields right covariance. -/
def compactCovariantAverage (v : C(K, V)) : C(K, V) :=
  ⟨fun k => ∫ m, σ m (v (k * i m)) ∂η, by
    have hc := continuous_parametric_integral_of_continuous (μ := η)
      (f := fun k m => σ m (v (k * i m))) (continuous_covariantIntegrand i hi σ hσ v)
      isCompact_univ
    simpa only [Measure.restrict_univ] using hc⟩

omit [IsTopologicalGroup M] [CompleteSpace V] in
@[simp] theorem compactCovariantAverage_apply (v : C(K, V)) (k : K) :
    compactCovariantAverage i hi σ hσ η v k = ∫ m, σ m (v (k * i m)) ∂η := rfl

/-- Left invariance of the averaging measure gives right covariance of the test. -/
theorem compactCovariantAverage_mul [η.IsMulLeftInvariant] (v : C(K, V)) (k : K) (r : M) :
    compactCovariantAverage i hi σ hσ η v (k * i r) =
      σ r⁻¹ (compactCovariantAverage i hi σ hσ η v k) := by
  simp only [compactCovariantAverage_apply]
  rw [← (σ r⁻¹).integral_comp_comm (integrable_covariantIntegrand i hi σ hσ η v k)]
  let f (m : M) := σ m (v ((k * i r) * i m))
  change (∫ m, f m ∂η) = _
  rw [← integral_mul_left_eq_self f r⁻¹]
  apply integral_congr_ae (Filter.Eventually.of_forall fun m => ?_)
  have he : (k * i r) * i (r⁻¹ * m) = k * i m := by
    rw [mul_assoc, ← i.map_mul, ← mul_assoc r, mul_inv_cancel, one_mul]
  change σ (r⁻¹ * m) (v ((k * i r) * i (r⁻¹ * m))) = _
  rw [he, map_mul]
  rfl

variable (hu : ∀ (m : M) (v : V), ‖σ m v‖ = ‖v‖)

include hu in
omit [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] [CompleteSpace V] in
private theorem inner_action_eq_inner_inv (m : M) (a b : V) :
    inner ℂ (σ m a) b = inner ℂ a (σ m⁻¹ b) := by
  have hb : σ m (σ m⁻¹ b) = b := by
    change (σ m * σ m⁻¹) b = b
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  calc
    _ = inner ℂ (σ m a) (σ m (σ m⁻¹ b)) := by rw [hb]
    _ = _ := (LinearMap.norm_map_iff_inner_map_map (σ m).toLinearMap).1 (hu m) _ _

include hu in
omit [IsTopologicalGroup M] [CompleteSpace V] in
/-- The covariant average is bounded by the supremum norm of the original test. -/
theorem norm_compactCovariantAverage_le (v : C(K, V)) :
    ‖compactCovariantAverage i hi σ hσ η v‖ ≤ ‖v‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun k => ?_
  rw [compactCovariantAverage_apply]
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const (μ := η)
    (Filter.Eventually.of_forall fun m => (hu m _).trans_le (v.norm_coe_le_norm _))

include hu in
omit [IsTopologicalGroup M] [CompleteSpace V] in
/-- A common bound on the test differences before averaging also bounds the
averaged difference. -/
theorem norm_sub_compactCovariantAverage_le (v : C(K, V)) (k l : K) (D : ℝ)
    (hD : ∀ m : M, ‖v (k * i m) - v (l * i m)‖ ≤ D) :
    ‖compactCovariantAverage i hi σ hσ η v k - compactCovariantAverage i hi σ hσ η v l‖ ≤ D := by
  simp only [compactCovariantAverage_apply]
  rw [← integral_sub (integrable_covariantIntegrand i hi σ hσ η v k)
    (integrable_covariantIntegrand i hi σ hσ η v l)]
  have hbound : ∀ᵐ m ∂η, ‖σ m (v (k * i m)) - σ m (v (l * i m))‖ ≤ D :=
    Filter.Eventually.of_forall fun m => by rw [← map_sub, hu]; exact hD m
  simpa [measureReal_def] using norm_integral_le_of_norm_le_const hbound

omit [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M]
  [SecondCountableTopology M] [BorelSpace M] [IsProbabilityMeasure η] in
private theorem integral_inner_left {f : M → V} (hf : Integrable f η) (z : V) :
    (∫ m, inner ℂ (f m) z ∂η) = inner ℂ (∫ m, f m ∂η) z := by
  calc
    _ = ∫ m, starRingEnd ℂ (inner ℂ z (f m)) ∂η :=
      integral_congr_ae (Filter.Eventually.of_forall fun m => (inner_conj_symm _ _).symm)
    _ = _ := by rw [integral_conj, integral_inner hf, inner_conj_symm]

section Pairing

variable [MeasurableSpace K] [BorelSpace K]
  (μ : Measure K) [IsFiniteMeasure μ] [μ.IsMulRightInvariant]

include hu in
omit [IsTopologicalGroup M] in
/-- Averaging the test preserves its compact pairing with a covariant section. -/
theorem integral_inner_compactCovariantAverage (v q : C(K, V))
    (hq : ∀ k m, q (k * i m) = σ m⁻¹ (q k)) :
    (∫ k, inner ℂ (compactCovariantAverage i hi σ hσ η v k) (q k) ∂μ) =
      ∫ k, inner ℂ (v k) (q k) ∂μ := by
  let f (k : K) (m : M) := inner ℂ (σ m (v (k * i m))) (q k)
  have hf : Continuous (Function.uncurry f) :=
    (continuous_covariantIntegrand i hi σ hσ v).inner (q.continuous.comp continuous_fst)
  have hfint : Integrable (Function.uncurry f) (μ.prod η) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ k, ∫ m, f k m ∂η ∂μ := by
      apply integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      rw [compactCovariantAverage_apply, ← integral_inner_left η
        (integrable_covariantIntegrand i hi σ hσ η v k) (q k)]
    _ = ∫ m, ∫ k, f k m ∂μ ∂η := integral_integral_swap hfint
    _ = _ := by
      have hm (m : M) : (∫ k, f k m ∂μ) = ∫ k, inner ℂ (v k) (q k) ∂μ := by
        rw [← integral_mul_right_eq_self (fun k => inner ℂ (v k) (q k)) (i m)]
        apply integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        change inner ℂ (σ m (v (k * i m))) (q k) = _
        rw [inner_action_eq_inner_inv σ hu, hq]
      simp [hm, measureReal_def]

end Pairing

/-- The unaveraged vector test from a continuous section, a fixed basepoint
and the two vectors in a matrix coefficient. -/
def compactSectionKernelTest (u : C(K, V)) (x : K) (w y : V) : C(K, V) :=
  ⟨fun k => inner ℂ (u (x * k⁻¹)) w • y,
    ((u.continuous.comp (continuous_const.mul continuous_inv)).inner continuous_const).smul
      continuous_const⟩

omit [CompactSpace K] [SecondCountableTopology K] [CompleteSpace V] in
@[simp] theorem compactSectionKernelTest_apply (u : C(K, V)) (x k : K) (w y : V) :
    compactSectionKernelTest u x w y k = inner ℂ (u (x * k⁻¹)) w • y := rfl

include hu in
omit [IsTopologicalGroup M] [CompleteSpace V] in
/-- A uniform first difference bound on a section gives a bound for the
averaged kernel test at the identity. -/
theorem norm_sub_compactCovariantKernelTest_le (u : C(K, V)) (x l : K) (w y : V) (D : ℝ)
    (hD : ∀ k : K, ‖u (k * l⁻¹) - u k‖ ≤ D) :
    let v := compactCovariantAverage i hi σ hσ η (compactSectionKernelTest u x w y)
    ‖v l - v 1‖ ≤ D * ‖w‖ * ‖y‖ := by
  apply norm_sub_compactCovariantAverage_le i hi σ hσ η hu
  intro m
  simp only [compactSectionKernelTest_apply, one_mul, mul_inv_rev, ← mul_assoc, ← sub_smul,
    ← inner_sub_left, norm_smul]
  exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _))) (norm_nonneg _)

include hu in
/-- The exact identity pairing of an averaged kernel test is the leading
scalar of the rank-one average applied to the section value. -/
theorem inner_compactCovariantKernelTest_one_eq [η.IsMulRightInvariant]
    [FiniteDimensional ℂ V] (hirr : IsTopologicallyIrreducible σ)
    (u : C(K, V)) (hcov : ∀ k m, u (k * i m) = σ m⁻¹ (u k))
    (x : K) (w y z : V) :
    inner ℂ (compactCovariantAverage i hi σ hσ η (compactSectionKernelTest u x w y) 1) z =
      (inner ℂ w z / (Module.finrank ℂ V : ℂ)) * inner ℂ y (u x) := by
  rw [compactCovariantAverage_apply, ← integral_inner_left η
    (integrable_covariantIntegrand i hi σ hσ η (compactSectionKernelTest u x w y) 1) z]
  have hchange (m : M) :
      inner ℂ (σ m (compactSectionKernelTest u x w y (1 * i m))) z =
        inner ℂ y (inner ℂ w (σ m (u x)) • σ m⁻¹ z) := by
    have hcov' : u (x * (i m)⁻¹) = σ m (u x) := by rw [← map_inv, hcov, inv_inv]
    rw [one_mul, compactSectionKernelTest_apply, hcov', map_smul,
      inner_smul_left, inner_smul_right, inner_conj_symm, inner_action_eq_inner_inv σ hu]
  simp_rw [hchange]
  have hint : Integrable (fun m => inner ℂ w (σ m (u x)) • σ m⁻¹ z) η :=
    (((continuous_const.inner (hσ.comp (continuous_id.prodMk continuous_const))).smul
      (hσ.comp (continuous_inv.prodMk continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
  rw [integral_inner hint, integral_inner_smul_inv_eq σ η hσ hu hirr, inner_smul_right]

end

end Langlands.Archimedean
