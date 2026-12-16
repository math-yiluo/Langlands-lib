import Langlands.Global.GeneralLinearResidualDatumAlignedLimit

/-! # Bounds for the interval parameters on auxiliary discs -/
noncomputable section
open Complex Langlands.Analysis Metric Set Submodule
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Langlands.Global.GeneralLinearResidual.HeightIntervalChart
variable {b : ℕ} (D : HeightIntervalChart b)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d
local notation "Z" => (Fin b → ℂ)
local notation "W" => Equiv.Perm (Fin b)

/-- Compact set obtained by setting the imaginary plane variable to zero
while retaining the full complex disc displacement. -/
def discBaseSet (x : D.Centre) (u : E) (l r R : ℝ) : Set Z :=
  (fun p : ℝ × ℂ => D.perturbedLine x u 0 p.1 p.2) '' (Icc l r ×ˢ closedBall 0 R)

theorem isCompact_discBaseSet (x : D.Centre) (u : E) (l r R : ℝ) :
    IsCompact (D.discBaseSet x u l r R) := by
  apply (isCompact_Icc.prod (isCompact_closedBall (0 : ℂ) R)).image
  unfold perturbedLine
  exact (((D.differentiable_lineParameter x u 0).continuous.comp
    Complex.continuous_ofReal).comp continuous_fst).add (continuous_snd.smul continuous_const)

theorem norm_perturbedLine_sub_le (x : D.Centre) {u : E} (hu : ‖u‖ = 1)
    (w : (ℝ ∙ u)ᗮ) (ζ z : ℂ) :
    ‖D.perturbedLine x u w ζ z - D.perturbedLine x u 0 ζ.re z‖ ≤
      ‖unitLineCoordinates u hu (w, ζ.im)‖ := by
  let e := intervalCentreEuclideanEquiv D.m D.d D.hm
  let v := unitLineCoordinates u hu (w, ζ.im)
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h : (D.perturbedLine x u w ζ z - D.perturbedLine x u 0 ζ.re z) i =
      ((e.symm v).val (D.slots i).1 : ℂ) * I := by
    apply Complex.ext <;>
      simp [perturbedLine, lineParameter, intervalArray, intervalCentreLine,
        e, v, unitLineCoordinates_apply]
  rw [h, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]
  have hv := PiLp.norm_apply_le (e (e.symm v)).val (D.slots i)
  change ‖(e.symm v).val (D.slots i).1‖ ≤ ‖e (e.symm v)‖ at hv
  rwa [e.apply_symm_apply] at hv

theorem perturbedLine_strip_bound (x : D.Centre) {u : E} (hu : ‖u‖ = 1) (l r R : ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (w : (ℝ ∙ u)ᗮ) (ζ : ℂ), ζ.re ∈ Icc l r → ∀ z ∈ closedBall (0 : ℂ) R,
      1 + ‖D.perturbedLine x u w ζ z‖ ≤ A * (1 + ‖unitLineCoordinates u hu (w, ζ.im)‖) := by
  obtain ⟨B, hB⟩ := (D.isCompact_discBaseSet x u l r R).exists_bound_of_continuousOn
    (continuous_id (X := Z)).continuousOn
  refine ⟨1 + |B|, by positivity, fun w ζ hζ z hz => ?_⟩
  have h₀ : ‖D.perturbedLine x u 0 ζ.re z‖ ≤ |B| :=
    (hB _ ⟨(ζ.re, z), ⟨hζ, hz⟩, rfl⟩).trans (le_abs_self _)
  have h := (norm_le_norm_sub_add (D.perturbedLine x u w ζ z)
    (D.perturbedLine x u 0 ζ.re z)).trans
    (add_le_add (D.norm_perturbedLine_sub_le x hu w ζ z) h₀)
  nlinarith [mul_nonneg (abs_nonneg B) (norm_nonneg (unitLineCoordinates u hu (w, ζ.im)))]

theorem weylHeightTest_disc_bound (x : D.Centre) (u : E) (l r R : ℝ) (y y' : Fin b → ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (w : E) (ζ : ℂ), ζ.re ∈ Icc l r → ∀ z ∈ closedBall (0 : ℂ) R,
      ∀ τ : W, ‖weylHeightTest τ y y' (D.perturbedLine x u w ζ z)‖ ≤ A := by
  have h (τ : W) := (D.isCompact_discBaseSet x u l r R).exists_bound_of_continuousOn
    (weylHeightTest_differentiable τ y y').continuous.continuousOn
  choose B hB using h
  refine ⟨∑ τ, |B τ|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun w ζ hζ z hz τ => ?_⟩
  have he : ‖weylHeightTest τ y y' (D.perturbedLine x u w ζ z)‖ =
      ‖weylHeightTest τ y y' (D.perturbedLine x u 0 ζ.re z)‖ := by
    apply norm_weylHeightTest_eq
    intro i
    simp [perturbedLine, lineParameter, intervalArray, intervalCentreLine]
  rw [he]
  exact ((hB τ _ ⟨(ζ.re, z), ⟨hζ, hz⟩, rfl⟩).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun σ => |B σ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ τ))

theorem alignedPoleProduct_bound (t : Fin D.k → ℤ) (P : Finset (Fin D.k × Fin D.k)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s : Z, ‖D.alignedPoleProduct t P s‖ ≤ B * (1 + ‖s‖) ^ P.card := by
  let T : Fin D.k → ℂ := fun j => t j
  refine ⟨(2 * (1 + ‖T‖)) ^ P.card, by positivity, fun s => ?_⟩
  have hi (i : Fin D.k) : ‖D.intervalShift t s i‖ ≤ ‖s‖ + ‖T‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_le_pi_norm s _) (norm_le_pi_norm T i))
  rw [alignedPoleProduct, Complex.norm_prod, ← mul_pow, ← Finset.prod_const]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p _ => ?_)
  rw [norm_pow, D.alignedPoleOrder_eq]
  have h := (norm_sub_le _ _).trans (add_le_add (hi p.1) (hi p.2))
  split <;> simp only [pow_one, pow_zero] <;>
    nlinarith [norm_nonneg s, norm_nonneg T, mul_nonneg (norm_nonneg T) (norm_nonneg s)]

end Langlands.Global.GeneralLinearResidual.HeightIntervalChart
