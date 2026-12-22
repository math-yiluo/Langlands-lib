import Langlands.Endoscopy.EllipticSL2.RealJacobian
import Langlands.Endoscopy.EllipticSL2.RealPlane
import Langlands.Endoscopy.EllipticSL2.GroupIntegral

/-! # The real elliptic group orbital difference -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra ContDiff
open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2.RealSheets

/-- Half-trace, antisymmetric entry, half-difference of diagonal entries and symmetric entry. -/
def matrixCoords (g : SL(2, ℝ)) : (ℝ × ℝ) × (ℝ × ℝ) :=
  (((g.val 0 0 + g.val 1 1) / 2, (g.val 0 1 - g.val 1 0) / 2),
   ((g.val 0 0 - g.val 1 1) / 2, (g.val 0 1 + g.val 1 0) / 2))

theorem matrixCoords_proper : IsProperMap matrixCoords := by
  let h := fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
    !![p.1.1 + p.2.1, p.2.2 + p.1.2; p.2.2 - p.1.2, p.1.1 - p.2.1]
  refine isProperMap_of_comp_of_t2 (g := h) (by unfold matrixCoords; fun_prop) ?_ ?_
  · apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h] <;> fun_prop
  · have he : h ∘ matrixCoords = fun g : SL(2, ℝ) => g.val := by
      funext g
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h, matrixCoords] <;> ring
    rw [he]
    exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.isProperMap

/-- Restriction of a test in the four real coordinates to the group. -/
def restrict (f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) : SL(2, ℝ) → ℂ := f ∘ matrixCoords

variable {d : ℝ} {z : Torus d} {f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ}

theorem restrict_continuous (hf : Continuous f) : Continuous (restrict f) :=
  hf.comp matrixCoords_proper.continuous

theorem restrict_compact (hc : HasCompactSupport f) : HasCompactSupport (restrict f) := by
  apply HasCompactSupport.intro (matrixCoords_proper.isCompact_preimage hc)
  intro g hg
  exact image_eq_zero_of_notMem_tsupport (f := f) (x := matrixCoords g) hg

private theorem matrixCoords_of_row {g : SL(2, ℝ)} {a b x y : ℝ} (hy : y ≠ 0)
    (hn : a ^ 2 - d * b ^ 2 = 1) (ht : g.val.trace = 2 * a)
    (hx : g.val 0 0 = a + x) (hr : g.val 0 1 = y) :
    matrixCoords g = ((a, wCoord (x ^ 2 - d * b ^ 2) y), (x, vCoord (x ^ 2 - d * b ^ 2) y)) := by
  rw [Matrix.trace_fin_two, hx] at ht
  have hu : g.val 1 1 = a - x := by linarith
  have h := g.property
  rw [Matrix.det_fin_two, hx, hu, hr] at h
  have hl : g.val 1 0 = -(x ^ 2 - d * b ^ 2) / y := by
    apply (eq_div_iff hy).mpr
    linear_combination hn - h
  unfold matrixCoords wCoord vCoord
  rw [hx, hr, hl, hu]
  ext <;> dsimp <;> ring

theorem restrict_conjugate (hd : d < 0) (hz : z.val.val.im ≠ 0)
    (f : (ℝ × ℝ) × (ℝ × ℝ) → ℂ) (g : SL(2, ℝ)) :
    restrict f (g⁻¹ * embed d z * g) =
      planeTest d f (z.val.val.re, z.val.val.im) (RealPlane.coord d g) := by
  have ht : (g⁻¹ * embed d z * g).val.trace = 2 * z.val.val.re := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      Matrix.trace_mul_cycle, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, one_mul, trace_embed]
  have hn : z.val.val.re ^ 2 - d * z.val.val.im ^ 2 = 1 := by
    have e := norm_one z
    rw [QuadraticAlgebra.norm_def] at e
    linear_combination e
  obtain ⟨hx,hr⟩ := Prod.mk.inj (embed_conjugate_row z g)
  have hy := mul_ne_zero hz (RealPlane.height_pos hd g).ne'
  simp only [restrict, Function.comp_apply, matrixCoords_of_row hy hn ht hx hr,
    planeTest, RealPlane.coord, Real.exp_log (RealPlane.height_pos hd g)]

theorem scaled_neg_one (z : Torus d) : scaled z (-1) = embed d z⁻¹ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [scaled, embed_val, matrix_apply]

variable [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]

include μ in
theorem planeTest_integrable (hd : d < 0) (hz : z.val.val.im ≠ 0)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Integrable (planeTest d f (z.val.val.re, z.val.val.im)) := by
  let : Fact (¬ IsSquare d) := ⟨not_isSquare_of_neg hd⟩
  rw [← RealPlane.integrable_coord_iff μ hd (planeTest_continuous hf hz)]
  have hp : IsProperMap (fun g : SL(2, ℝ) => g⁻¹ * embed d z * g) := orbitRep_proper hz 1 false
  have he : planeTest d f (z.val.val.re, z.val.val.im) ∘ RealPlane.coord d =
      restrict f ∘ fun g => g⁻¹ * embed d z * g :=
    funext fun g => (restrict_conjugate hd hz f g).symm
  rw [he]
  apply ((restrict_continuous hf).comp hp.continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (hp.isCompact_preimage (restrict_compact hc))
  intro g hg
  exact image_eq_zero_of_notMem_tsupport (f := restrict f) (x := g⁻¹ * embed d z * g) hg

theorem groupOrbit_sheet (hd : d < 0) (hf : Continuous f) (hc : HasCompactSupport f)
    {ε : ℝ} (he : ε ^ 2 = 1) (hb : 0 < ε * z.val.val.im) :
    groupOrbit μ (restrict f) (embed d z) =
      (RealPlane.scale μ hd : ℝ) • |z.val.val.im|⁻¹ •
        ∫ y, sheet d ε f (z.val.val.re, z.val.val.im) y := by
  have hz := right_ne_zero_of_mul hb.ne'
  simp only [groupOrbit, restrict_conjugate hd hz]
  rw [RealPlane.integral_coord μ hd (planeTest_continuous hf hz),
    integral_planeTest hd hf hc he hb (planeTest_integrable μ hd hz hf hc)]

theorem groupOrbit_scaled_sheet (hd : d < 0) (hf : Continuous f) (hc : HasCompactSupport f)
    {ε : ℝ} (he : ε ^ 2 = 1) (hb : 0 < ε * z.val.val.im) :
    groupOrbit μ (restrict f) (scaled z (-1)) =
      (RealPlane.scale μ hd : ℝ) • |z.val.val.im|⁻¹ •
        ∫ y, sheet d (-ε) f (z.val.val.re, z.val.val.im) y := by
  rw [scaled_neg_one]
  have h : 0 < -ε * (z⁻¹).val.val.im := by
    rw [torus_inv_val]
    simpa using hb
  rw [groupOrbit_sheet μ hd hf hc (show (-ε) ^ 2 = 1 by rwa [neg_sq]) h,
    torus_inv_val]
  simp [sheet, radicand]

/-- The signed group orbital difference after multiplication by the signed coordinate `b`. -/
theorem groupOrbit_difference (hd : d < 0) (hz : z.val.val.im ≠ 0)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    z.val.val.im • (groupOrbit μ (restrict f) (embed d z) - groupOrbit μ (restrict f) (scaled z (-1))) =
      (RealPlane.scale μ hd : ℝ) • integral d f (z.val.val.re, z.val.val.im) := by
  rw [integral_regular hf hc hd hz]
  rcases lt_or_gt_of_ne hz with h | h
  · have hb : 0 < -1 * z.val.val.im := by simpa using h
    rw [groupOrbit_sheet μ hd hf.continuous hc (by norm_num : (-1 : ℝ)^2 = 1) hb,
      groupOrbit_scaled_sheet μ hd hf.continuous hc (by norm_num : (-1 : ℝ)^2 = 1) hb,
      neg_neg, abs_of_neg h, inv_neg, neg_smul, neg_smul, smul_neg, smul_neg, neg_sub_neg,
      ← smul_sub, ← smul_sub, smul_comm, smul_inv_smul₀ hz]
  · have hb : 0 < 1 * z.val.val.im := by simpa using h
    rw [groupOrbit_sheet μ hd hf.continuous hc (by norm_num : (1 : ℝ)^2 = 1) hb,
      groupOrbit_scaled_sheet μ hd hf.continuous hc (by norm_num : (1 : ℝ)^2 = 1) hb,
      abs_of_pos h, ← smul_sub, ← smul_sub, smul_comm, smul_inv_smul₀ hz]

end Langlands.Endoscopy.EllipticSL2.RealSheets
