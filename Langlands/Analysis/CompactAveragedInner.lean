import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Averaging an inner product over a compact group

Let `σ` be a jointly continuous action of a compact group `K` on a complex Hilbert space `E` and
`μ` a probability measure on `K`. The space `AveragedSpace σ μ` is the vector space of `E` with
the inner product `⟪x, y⟫' = ∫ ⟪σ(k⁻¹) x, σ(k⁻¹) y⟫ dμ(k)`. Its norm is equivalent to the norm
of `E`, so it is again a Hilbert space and the identity map is a bounded linear isomorphism
`toAveragedL`. When `μ` is left invariant, every `σ(k)` preserves the averaged inner product.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

set_option autoImplicit false

namespace Langlands.Analysis.CompactAveragedInner

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

variable (σ : K →* (E →L[ℂ] E)) (μ : Measure K)

/-- The vector space of `E`, to be equipped with the averaged inner product. -/
def AveragedSpace (_σ : K →* (E →L[ℂ] E)) (_μ : Measure K) : Type _ := E

instance : AddCommGroup (AveragedSpace σ μ) := inferInstanceAs (AddCommGroup E)

instance : Module ℂ (AveragedSpace σ μ) := inferInstanceAs (Module ℂ E)

/-- The identity of the underlying vector spaces. -/
def toAveraged : E ≃ₗ[ℂ] AveragedSpace σ μ := LinearEquiv.refl ℂ E

/-- The averaged inner product `∫ ⟪σ(k⁻¹) x, σ(k⁻¹) y⟫ dμ(k)`. -/
def averagedInner (x y : E) : ℂ := ∫ k, ⟪σ k⁻¹ x, σ k⁻¹ y⟫_ℂ ∂μ

variable {σ μ}

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] [CompleteSpace E] in
theorem continuous_orbit_inv (hσ : Continuous fun p : K × E => σ p.1 p.2) (x : E) :
    Continuous fun k : K => σ k⁻¹ x :=
  hσ.comp (continuous_inv.prodMk continuous_const)

omit [CompleteSpace E] in
theorem integrable_inner (hσ : Continuous fun p : K × E => σ p.1 p.2) [IsFiniteMeasure μ]
    (x y : E) : Integrable (fun k => ⟪σ k⁻¹ x, σ k⁻¹ y⟫_ℂ) μ :=
  ((continuous_orbit_inv hσ x).inner (continuous_orbit_inv hσ y)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K] in
/-- The operators `σ(k)` are uniformly bounded (Banach–Steinhaus). -/
theorem exists_norm_le (hσ : Continuous fun p : K × E => σ p.1 p.2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : K) (x : E), ‖σ k x‖ ≤ C * ‖x‖ := by
  have hpt : ∀ x : E, ∃ C, ∀ k : K, ‖σ k x‖ ≤ C := by
    intro x
    have hc : Continuous fun k : K => σ k x := hσ.comp (continuous_id.prodMk continuous_const)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨C, fun k => hC k (Set.mem_univ k)⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨max C 1, lt_max_of_lt_right one_pos, fun k x => ?_⟩
  calc ‖σ k x‖ ≤ ‖σ k‖ * ‖x‖ := (σ k).le_opNorm x
    _ ≤ max C 1 * ‖x‖ := by
      gcongr
      exact (hC k).trans (le_max_left _ _)

omit [CompleteSpace E] in
theorem re_averagedInner_self (hσ : Continuous fun p : K × E => σ p.1 p.2) [IsFiniteMeasure μ]
    (x : E) : RCLike.re (averagedInner σ μ x x) = ∫ k, ‖σ k⁻¹ x‖ ^ 2 ∂μ := by
  rw [averagedInner, ← integral_re (integrable_inner hσ x x)]
  congr 1
  funext k
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]

omit [CompleteSpace E] in
/-- The averaged norm is equivalent to the norm of `E`. -/
theorem averaged_bounds (hσ : Continuous fun p : K × E => σ p.1 p.2) [IsProbabilityMeasure μ]
    {C : ℝ} (hC0 : 0 < C) (hC : ∀ (k : K) (x : E), ‖σ k x‖ ≤ C * ‖x‖) (x : E) :
    (‖x‖ / C) ^ 2 ≤ RCLike.re (averagedInner σ μ x x) ∧
      RCLike.re (averagedInner σ μ x x) ≤ (C * ‖x‖) ^ 2 := by
  rw [re_averagedInner_self hσ]
  have hint : Integrable (fun k => ‖σ k⁻¹ x‖ ^ 2) μ :=
    ((continuous_orbit_inv hσ x).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  constructor
  · have hle : ∀ k, (‖x‖ / C) ^ 2 ≤ ‖σ k⁻¹ x‖ ^ 2 := by
      intro k
      have h1 : ‖x‖ ≤ C * ‖σ k⁻¹ x‖ := by
        have hk : σ k (σ k⁻¹ x) = x :=
          congrArg (· x) (show σ k * σ k⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
        calc ‖x‖ = ‖σ k (σ k⁻¹ x)‖ := by rw [hk]
          _ ≤ C * ‖σ k⁻¹ x‖ := hC k _
      have h2 : ‖x‖ / C ≤ ‖σ k⁻¹ x‖ := by
        rw [div_le_iff₀ hC0]
        linarith [mul_comm C ‖σ k⁻¹ x‖]
      exact pow_le_pow_left₀ (by positivity) h2 2
    calc (‖x‖ / C) ^ 2 = ∫ _k, (‖x‖ / C) ^ 2 ∂μ := by simp
      _ ≤ _ := integral_mono (integrable_const _) hint hle
  · have hle : ∀ k, ‖σ k⁻¹ x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := fun k =>
      pow_le_pow_left₀ (norm_nonneg _) (hC _ _) 2
    calc _ ≤ ∫ _k, (C * ‖x‖) ^ 2 ∂μ := integral_mono hint (integrable_const _) hle
      _ = _ := by simp

variable [hσ : Fact (Continuous fun p : K × E => σ p.1 p.2)] [IsProbabilityMeasure μ]

instance core : InnerProductSpace.Core ℂ (AveragedSpace σ μ) where
  inner x y := averagedInner σ μ ((toAveraged σ μ).symm x) ((toAveraged σ μ).symm y)
  conj_inner_symm x y := by
    simp only [averagedInner]
    rw [← integral_conj]
    congr 1
    funext k
    exact inner_conj_symm _ _
  re_inner_nonneg x := by
    rw [re_averagedInner_self hσ.out]
    exact integral_nonneg fun k => by positivity
  add_left x y z := by
    simp only [averagedInner, map_add, inner_add_left]
    exact integral_add (integrable_inner hσ.out _ _) (integrable_inner hσ.out _ _)
  smul_left x y r := by
    simp only [averagedInner, map_smul, inner_smul_left]
    exact integral_const_mul _ _
  definite x hx := by
    obtain ⟨C, hC0, hC⟩ := exists_norm_le hσ.out
    have h := (averaged_bounds hσ.out (μ := μ) hC0 hC ((toAveraged σ μ).symm x)).1
    have hx' : averagedInner σ μ ((toAveraged σ μ).symm x) ((toAveraged σ μ).symm x) = 0 := hx
    rw [hx', map_zero] at h
    have h0 : (‖(toAveraged σ μ).symm x‖ / C) ^ 2 = 0 := le_antisymm h (by positivity)
    have h1 : ‖(toAveraged σ μ).symm x‖ = 0 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h0
      rcases div_eq_zero_iff.mp this with h | h
      · exact h
      · exact absurd h hC0.ne'
    have h2 : (toAveraged σ μ).symm x = 0 := norm_eq_zero.mp h1
    simpa using congrArg (toAveraged σ μ) h2

instance : NormedAddCommGroup (AveragedSpace σ μ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)

instance : InnerProductSpace ℂ (AveragedSpace σ μ) :=
  InnerProductSpace.ofCore _

theorem inner_toAveraged (x y : E) :
    ⟪toAveraged σ μ x, toAveraged σ μ y⟫_ℂ = averagedInner σ μ x y := rfl

theorem norm_toAveraged_sq (x : E) :
    ‖toAveraged σ μ x‖ ^ 2 = RCLike.re (averagedInner σ μ x x) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_toAveraged]

/-- The identity map as a bounded linear isomorphism onto the averaged space. -/
def toAveragedL : E ≃L[ℂ] AveragedSpace σ μ :=
  (toAveraged σ μ).toContinuousLinearEquivOfBounds
    (Classical.choose (exists_norm_le hσ.out)) (Classical.choose (exists_norm_le hσ.out))
    (fun x => by
      obtain ⟨hC0, hC⟩ := Classical.choose_spec (exists_norm_le hσ.out)
      have h := (averaged_bounds hσ.out (μ := μ) hC0 hC x).2
      rw [← norm_toAveraged_sq] at h
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h)
    (fun y => by
      obtain ⟨hC0, hC⟩ := Classical.choose_spec (exists_norm_le hσ.out)
      set C := Classical.choose (exists_norm_le hσ.out)
      have h := (averaged_bounds hσ.out (μ := μ) hC0 hC ((toAveraged σ μ).symm y)).1
      rw [← norm_toAveraged_sq, LinearEquiv.apply_symm_apply] at h
      have h' : ‖(toAveraged σ μ).symm y‖ / C ≤ ‖y‖ :=
        (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp h
      rw [div_le_iff₀ hC0] at h'
      linarith [mul_comm C ‖y‖])

@[simp] theorem toAveragedL_apply (x : E) : toAveragedL (σ := σ) (μ := μ) x = toAveraged σ μ x :=
  rfl

@[simp] theorem toAveragedL_symm_apply (y : AveragedSpace σ μ) :
    (toAveragedL (σ := σ) (μ := μ)).symm y = (toAveraged σ μ).symm y :=
  rfl

instance : CompleteSpace (AveragedSpace σ μ) :=
  (completeSpace_congr (e := (toAveragedL (σ := σ) (μ := μ)).toEquiv)
    (toAveragedL (σ := σ) (μ := μ)).isUniformEmbedding).mp inferInstance

/-- For a left-invariant probability measure, every `σ(k)` preserves the averaged inner
product. -/
theorem inner_toAveraged_map [μ.IsMulLeftInvariant] (k : K) (x y : E) :
    ⟪toAveraged σ μ (σ k x), toAveraged σ μ (σ k y)⟫_ℂ =
      ⟪toAveraged σ μ x, toAveraged σ μ y⟫_ℂ := by
  rw [inner_toAveraged, inner_toAveraged, averagedInner, averagedInner]
  have h := integral_mul_left_eq_self (μ := μ)
    (fun k' : K => ⟪σ k'⁻¹ x, σ k'⁻¹ y⟫_ℂ) k⁻¹
  rw [← h]
  congr 1
  funext k'
  simp only [mul_inv_rev, inv_inv, map_mul]
  rfl

end Langlands.Analysis.CompactAveragedInner
