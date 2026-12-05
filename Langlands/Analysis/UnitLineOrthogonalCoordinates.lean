import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Langlands.Analysis.TruncatedTubeShiftSimplePoles

/-! # Orthogonal coordinates along a unit vector and truncated contour shifts

For a unit vector `u` of a finite-dimensional real inner product space `E`, the coordinates
`(w, t) ↦ w + t • u` on `(ℝ ∙ u)ᗮ × ℝ` preserve volume. They turn an integral over the closed
ball of radius `R` of `E` into an integral over a truncated tube, and with
`setIntegral_truncatedTube_sub_eq_indexedResidues` they give the residue identity for moving
the real part of such an integral in the direction `u`. See the paired Markdown. -/

noncomputable section

open Complex MeasureTheory Set Submodule Metric
open scoped RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For a unit vector `u`, the vector `y - ⟪u, y⟫ • u` is orthogonal to `u`. -/
theorem sub_inner_smul_mem_orthogonal {u : E} (hu : ‖u‖ = 1) (y : E) :
    y - ⟪u, y⟫ • u ∈ (ℝ ∙ u)ᗮ := by
  rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu]
  ring

/-- The orthogonal coordinates `(w, t) ↦ w + t • u` along a unit vector `u`, from the
orthogonal complement `(ℝ ∙ u)ᗮ` of the line through `u` times `ℝ` onto `E`, as a linear
equivalence. Its inverse is `y ↦ (y - ⟪u, y⟫ • u, ⟪u, y⟫)`. -/
def unitLineCoordinates (u : E) (hu : ‖u‖ = 1) : ((ℝ ∙ u)ᗮ × ℝ) ≃ₗ[ℝ] E where
  toFun p := (p.1 : E) + p.2 • u
  invFun y := (⟨y - ⟪u, y⟫ • u, sub_inner_smul_mem_orthogonal hu y⟩, ⟪u, y⟫)
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
    abel
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_add, smul_smul,
      RingHom.id_apply, smul_eq_mul]
  left_inv p := by
    have h0 : ⟪u, (p.1 : E)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp p.1.2
    have h1 : ⟪u, (p.1 : E) + p.2 • u⟫ = p.2 := by
      rw [inner_add_right, h0, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
      ring
    refine Prod.ext (Subtype.ext ?_) h1
    simp only [h1, add_sub_cancel_right]
  right_inv y := by
    simp only [sub_add_cancel]

@[simp]
theorem unitLineCoordinates_apply {u : E} (hu : ‖u‖ = 1) (p : (ℝ ∙ u)ᗮ × ℝ) :
    unitLineCoordinates u hu p = (p.1 : E) + p.2 • u :=
  rfl

theorem coe_unitLineCoordinates_symm_fst {u : E} (hu : ‖u‖ = 1) (y : E) :
    (((unitLineCoordinates u hu).symm y).1 : E) = y - ⟪u, y⟫ • u :=
  rfl

theorem unitLineCoordinates_symm_snd {u : E} (hu : ‖u‖ = 1) (y : E) :
    ((unitLineCoordinates u hu).symm y).2 = ⟪u, y⟫ :=
  rfl

/-- `unitLineCoordinates` is an isometry from the `L²` product `WithLp 2 ((ℝ ∙ u)ᗮ × ℝ)`. -/
def unitLineIsometry (u : E) (hu : ‖u‖ = 1) : WithLp 2 ((ℝ ∙ u)ᗮ × ℝ) ≃ₗᵢ[ℝ] E :=
  ((WithLp.linearEquiv 2 ℝ ((ℝ ∙ u)ᗮ × ℝ)).trans (unitLineCoordinates u hu)).isometryOfInner
    (by
      intro x y
      have hx : ⟪((WithLp.ofLp x).1 : E), u⟫ = 0 := by
        rw [real_inner_comm]
        exact mem_orthogonal_singleton_iff_inner_right.mp (WithLp.ofLp x).1.2
      have hy : ⟪u, ((WithLp.ofLp y).1 : E)⟫ = 0 :=
        mem_orthogonal_singleton_iff_inner_right.mp (WithLp.ofLp y).1.2
      change ⟪((WithLp.ofLp x).1 : E) + (WithLp.ofLp x).2 • u,
          ((WithLp.ofLp y).1 : E) + (WithLp.ofLp y).2 • u⟫ = _
      rw [WithLp.prod_inner_apply, Submodule.coe_inner, inner_add_left, inner_add_right,
        inner_add_right, real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, hx, hy, real_inner_self_eq_norm_sq, hu]
      simp only [RCLike.inner_apply, conj_trivial]
      ring)

/-- `unitLineCoordinates` carries the product of the volume measures of `(ℝ ∙ u)ᗮ` and `ℝ` to
the volume measure of `E`. -/
theorem measurePreserving_unitLineCoordinates [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {u : E} (hu : ‖u‖ = 1) :
    MeasurePreserving (unitLineCoordinates u hu) (volume.prod volume) volume := by
  rw [← Measure.volume_eq_prod]
  exact (unitLineIsometry u hu).measurePreserving.comp
    (WithLp.volume_preserving_toLp ((ℝ ∙ u)ᗮ) ℝ)

theorem measurableEmbedding_unitLineCoordinates [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {u : E} (hu : ‖u‖ = 1) :
    MeasurableEmbedding (unitLineCoordinates u hu) :=
  (unitLineCoordinates u hu).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding

/-- The preimage of the closed ball of radius `R` about `0` under `unitLineCoordinates` is the
truncated tube `{(w, t) | ‖w + t • u‖ ≤ R}`. -/
theorem preimage_unitLineCoordinates_closedBall {u : E} (hu : ‖u‖ = 1) (R : ℝ) :
    unitLineCoordinates u hu ⁻¹' closedBall 0 R =
      truncatedTube (fun w : (ℝ ∙ u)ᗮ => (w : E)) u R := by
  ext p
  simp only [mem_preimage, mem_closedBall, dist_zero_right, unitLineCoordinates_apply,
    mem_truncatedTube]

/-- **Integrals over a ball in orthogonal coordinates.** For a unit vector `u` of a
finite-dimensional real inner product space `E` and `F` a function on `(ℝ ∙ u)ᗮ × ℝ`, the
function `y ↦ F (y - ⟪u, y⟫ • u, ⟪u, y⟫)` is integrable on the closed ball of radius `R` about
`0` exactly when `F` is integrable on the truncated tube `{(w, t) | ‖w + t • u‖ ≤ R}`, and the
two integrals agree, for the volume measures of `E`, `(ℝ ∙ u)ᗮ` and `ℝ`. -/
theorem setIntegral_closedBall_eq_setIntegral_truncatedTube [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : E} (hu : ‖u‖ = 1) (F : (ℝ ∙ u)ᗮ × ℝ → ℂ) (R : ℝ) :
    (IntegrableOn (fun y => F ((unitLineCoordinates u hu).symm y)) (closedBall 0 R) ↔
        IntegrableOn F (truncatedTube (fun w : (ℝ ∙ u)ᗮ => (w : E)) u R)
          (volume.prod volume)) ∧
      ∫ y in closedBall (0 : E) R, F ((unitLineCoordinates u hu).symm y) =
        ∫ p in truncatedTube (fun w : (ℝ ∙ u)ᗮ => (w : E)) u R, F p ∂(volume.prod volume) := by
  have hmp := measurePreserving_unitLineCoordinates hu
  have hme := measurableEmbedding_unitLineCoordinates hu
  have hcomp : (fun y => F ((unitLineCoordinates u hu).symm y)) ∘ unitLineCoordinates u hu =
      F := by
    funext p
    simp only [Function.comp_apply, LinearEquiv.symm_apply_apply]
  constructor
  · rw [← hmp.integrableOn_comp_preimage hme, hcomp,
      preimage_unitLineCoordinates_closedBall hu R]
  · rw [← hmp.setIntegral_preimage_emb hme, preimage_unitLineCoordinates_closedBall hu R]
    simp only [LinearEquiv.symm_apply_apply]

/-- For `w` orthogonal to the unit vector `u`, the discriminant of `‖w + t • u‖ ≤ R` is
`R² - ‖w‖²`. -/
theorem lineBallDiscriminant_orthogonal {u : E} (hu : ‖u‖ = 1) (w : (ℝ ∙ u)ᗮ) (R : ℝ) :
    lineBallDiscriminant (w : E) u R = R ^ 2 - ‖w‖ ^ 2 := by
  have h0 : ⟪u, (w : E)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp w.2
  rw [lineBallDiscriminant, h0, hu, Submodule.norm_coe]
  ring

/-- For `w` orthogonal to the unit vector `u`, the computed lower bound
`lineBallLow` is `-√(R² - ‖w‖²)`. It is the lower endpoint of the ball
slice along `t ↦ w + t • u` when `‖w‖ ≤ R`. -/
theorem lineBallLow_orthogonal {u : E} (hu : ‖u‖ = 1) (w : (ℝ ∙ u)ᗮ) (R : ℝ) :
    lineBallLow (w : E) u R = -√(R ^ 2 - ‖w‖ ^ 2) := by
  have h0 : ⟪u, (w : E)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp w.2
  rw [lineBallLow, lineBallDiscriminant_orthogonal hu, h0, hu]
  ring

/-- For `w` orthogonal to the unit vector `u`, the computed upper bound
`lineBallHigh` is `√(R² - ‖w‖²)`. It is the upper endpoint of the ball
slice along `t ↦ w + t • u` when `‖w‖ ≤ R`. -/
theorem lineBallHigh_orthogonal {u : E} (hu : ‖u‖ = 1) (w : (ℝ ∙ u)ᗮ) (R : ℝ) :
    lineBallHigh (w : E) u R = √(R ^ 2 - ‖w‖ ^ 2) := by
  have h0 : ⟪u, (w : E)⟫ = 0 := mem_orthogonal_singleton_iff_inner_right.mp w.2
  rw [lineBallHigh, lineBallDiscriminant_orthogonal hu, h0, hu]
  ring

/-- The truncated tube `{(w, t) | ‖w + t • u‖ ≤ R}` over `(ℝ ∙ u)ᗮ` lies over the closed ball of
radius `R` of `(ℝ ∙ u)ᗮ`, since `‖w + t • u‖² = ‖w‖² + ‖t • u‖²`. -/
theorem truncatedTube_subset_closedBall_prod (u : E) (R : ℝ) :
    truncatedTube (fun w : (ℝ ∙ u)ᗮ => (w : E)) u R ⊆
      closedBall (0 : (ℝ ∙ u)ᗮ) R ×ˢ (univ : Set ℝ) := by
  intro p hp
  refine ⟨?_, mem_univ _⟩
  have h0 : ⟪(p.1 : E), p.2 • u⟫ = 0 := by
    rw [real_inner_smul_right, real_inner_comm,
      mem_orthogonal_singleton_iff_inner_right.mp p.1.2, mul_zero]
  have hsq := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  have hp' : ‖(p.1 : E) + p.2 • u‖ ≤ R := hp
  rw [mem_closedBall, dist_zero_right, ← Submodule.norm_coe]
  nlinarith [norm_nonneg (p.1 : E), norm_nonneg (p.2 • u), norm_nonneg ((p.1 : E) + p.2 • u),
    mul_self_nonneg ‖p.2 • u‖]

/-- On the truncated tube, restricting the measure of `(ℝ ∙ u)ᗮ` to its closed ball of radius
`R` does not change the product measure. -/
theorem restrict_prod_restrict_truncatedTube [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (u : E) (R : ℝ) :
    ((volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)).prod (volume : Measure ℝ)).restrict
        (truncatedTube (fun w : (ℝ ∙ u)ᗮ => (w : E)) u R) =
      ((volume : Measure (ℝ ∙ u)ᗮ).prod (volume : Measure ℝ)).restrict
        (truncatedTube (fun w : (ℝ ∙ u)ᗮ => (w : E)) u R) := by
  rw [Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict
      (measurableSet_truncatedTube measurable_subtype_coe u R),
    inter_eq_self_of_subset_left (truncatedTube_subset_closedBall_prod u R)]

/-- **Moving an integral over a ball across indexed simple poles, in orthogonal coordinates.**
Let `u` be a unit vector of a finite-dimensional real inner product space `E`, `W = (ℝ ∙ u)ᗮ`,
and for `y ∈ E` write `(y_W, y_u) = (y - ⟪u, y⟫ • u, ⟪u, y⟫)`, so that `y = y_W + y_u • u`.
For almost every `w` in the closed ball `‖w‖ ≤ R` of `W`, let
`f w = g w / ∏_{h ∈ P} (s - q h w)`, with `g w` complex differentiable on the rectangle with
real parts in `[b, a]` and imaginary parts in `[-ρ(w), ρ(w)]`, `ρ(w) = √(R² - ‖w‖²)`, and
with the poles `q h w` distinct, of real part strictly between `b` and `a` and of imaginary
part different from `±ρ(w)`. If `y ↦ f y_W (c + y_u i)` is integrable on the closed ball of
radius `R` of `E` for `c = a` and `c = b`, and the horizontal edge integrals at heights `±ρ(w)`
are integrable on the closed ball of `W`, then `i` times the difference of the ball integrals
at `c = a` and `c = b` is `2πi` times the integral over the ball of `W` of the sums of the
coefficients `indexedPoleCoefficient` of the poles with `-ρ(w) < Im (q h w) < ρ(w)`, plus the
difference of the integrals of the two horizontal edges. -/
theorem setIntegral_closedBall_sub_eq_indexedResidues [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {ι : Type*} [DecidableEq ι] {u : E} (hu : ‖u‖ = 1)
    (P : Finset ι) (q : ι → (ℝ ∙ u)ᗮ → ℂ) (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) {R : ℝ} (hR : 0 ≤ R)
    {b a : ℝ} (hba : b ≤ a)
    (hq : ∀ᵐ w ∂(volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)),
      Set.InjOn (fun h => q h w) P)
    (hP : ∀ᵐ w ∂(volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)),
      ∀ h ∈ P, b < (q h w).re ∧ (q h w).re < a)
    (hPim : ∀ᵐ w ∂(volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)), ∀ h ∈ P,
      (q h w).im ≠ -√(R ^ 2 - ‖w‖ ^ 2) ∧ (q h w).im ≠ √(R ^ 2 - ‖w‖ ^ 2))
    (hg : ∀ᵐ w ∂(volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)), DifferentiableOn ℂ (g w)
      (Icc b a ×ℂ Icc (-√(R ^ 2 - ‖w‖ ^ 2)) (√(R ^ 2 - ‖w‖ ^ 2))))
    (ha : IntegrableOn (fun y => g ((unitLineCoordinates u hu).symm y).1
      (a + ((unitLineCoordinates u hu).symm y).2 * I) / ∏ h ∈ P,
        ((a + ((unitLineCoordinates u hu).symm y).2 * I : ℂ) -
          q h ((unitLineCoordinates u hu).symm y).1)) (closedBall 0 R))
    (hb : IntegrableOn (fun y => g ((unitLineCoordinates u hu).symm y).1
      (b + ((unitLineCoordinates u hu).symm y).2 * I) / ∏ h ∈ P,
        ((b + ((unitLineCoordinates u hu).symm y).2 * I : ℂ) -
          q h ((unitLineCoordinates u hu).symm y).1)) (closedBall 0 R))
    (htop : IntegrableOn (fun w => horizontalSegmentIntegral
      (fun s => g w s / ∏ h ∈ P, (s - q h w)) b a (√(R ^ 2 - ‖w‖ ^ 2))) (closedBall 0 R))
    (hbot : IntegrableOn (fun w => horizontalSegmentIntegral
      (fun s => g w s / ∏ h ∈ P, (s - q h w)) b a (-√(R ^ 2 - ‖w‖ ^ 2))) (closedBall 0 R)) :
    I * (∫ y in closedBall (0 : E) R, g ((unitLineCoordinates u hu).symm y).1
          (a + ((unitLineCoordinates u hu).symm y).2 * I) / ∏ h ∈ P,
            ((a + ((unitLineCoordinates u hu).symm y).2 * I : ℂ) -
              q h ((unitLineCoordinates u hu).symm y).1)) -
        I * (∫ y in closedBall (0 : E) R, g ((unitLineCoordinates u hu).symm y).1
          (b + ((unitLineCoordinates u hu).symm y).2 * I) / ∏ h ∈ P,
            ((b + ((unitLineCoordinates u hu).symm y).2 * I : ℂ) -
              q h ((unitLineCoordinates u hu).symm y).1)) =
      (2 * Real.pi : ℂ) * I *
          (∫ w in closedBall (0 : (ℝ ∙ u)ᗮ) R,
            ∑ h ∈ P with -√(R ^ 2 - ‖w‖ ^ 2) < (q h w).im ∧ (q h w).im < √(R ^ 2 - ‖w‖ ^ 2),
              indexedPoleCoefficient (g w) P (fun k => q k w) h) +
        ((∫ w in closedBall (0 : (ℝ ∙ u)ᗮ) R,
            horizontalSegmentIntegral (fun s => g w s / ∏ h ∈ P, (s - q h w)) b a
              (√(R ^ 2 - ‖w‖ ^ 2))) -
          ∫ w in closedBall (0 : (ℝ ∙ u)ᗮ) R,
            horizontalSegmentIntegral (fun s => g w s / ∏ h ∈ P, (s - q h w)) b a
              (-√(R ^ 2 - ‖w‖ ^ 2))) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hmeas := restrict_prod_restrict_truncatedTube u R
  have hA := setIntegral_closedBall_eq_setIntegral_truncatedTube hu
    (fun p => g p.1 (a + p.2 * I) / ∏ h ∈ P, ((a + p.2 * I : ℂ) - q h p.1)) R
  have hB := setIntegral_closedBall_eq_setIntegral_truncatedTube hu
    (fun p => g p.1 (b + p.2 * I) / ∏ h ∈ P, ((b + p.2 * I : ℂ) - q h p.1)) R
  have ha' : IntegrableOn (fun p : (ℝ ∙ u)ᗮ × ℝ => g p.1 (a + p.2 * I) /
      ∏ h ∈ P, ((a + p.2 * I : ℂ) - q h p.1)) (truncatedTube (fun w : (ℝ ∙ u)ᗮ => (w : E)) u R)
      ((volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)).prod volume) := by
    unfold IntegrableOn
    rw [hmeas]
    exact hA.1.mp ha
  have hb' : IntegrableOn (fun p : (ℝ ∙ u)ᗮ × ℝ => g p.1 (b + p.2 * I) /
      ∏ h ∈ P, ((b + p.2 * I : ℂ) - q h p.1)) (truncatedTube (fun w : (ℝ ∙ u)ᗮ => (w : E)) u R)
      ((volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)).prod volume) := by
    unfold IntegrableOn
    rw [hmeas]
    exact hB.1.mp hb
  rw [hA.2, hB.2]
  have key := setIntegral_truncatedTube_sub_eq_indexedResidues
    (volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)) P q g
    (fun w : (ℝ ∙ u)ᗮ => (w : E)) hu0 hR (measurableSet_truncatedTube measurable_subtype_coe u R)
    hba hq hP
    (by simpa only [lineBallLow_orthogonal hu, lineBallHigh_orthogonal hu] using hPim)
    (by simpa only [lineBallLow_orthogonal hu, lineBallHigh_orthogonal hu] using hg)
    ha' hb'
    (by simpa only [IntegrableOn, lineBallHigh_orthogonal hu] using htop)
    (by simpa only [IntegrableOn, lineBallLow_orthogonal hu] using hbot)
  rw [hmeas] at key
  simpa only [lineBallLow_orthogonal hu, lineBallHigh_orthogonal hu] using key

end Langlands.Analysis
