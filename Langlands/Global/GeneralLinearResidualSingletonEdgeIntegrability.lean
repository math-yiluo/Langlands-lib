import Langlands.Analysis.LinearGraphBallEdgeIntegrability
import Langlands.Global.GeneralLinearResidualSingletonEdgeResolvent

/-! # Integrability and resolvents of singleton contour edges -/

noncomputable section

open Complex Filter Langlands.Analysis MeasureTheory MeasureTheory.Measure Metric Set
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

private theorem exists_pole_gap {ι : Type*} (S : Finset ι) (s : ι → ℝ)
    (hs : Set.InjOn s S) :
    ∃ δ > 0, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 2 * δ ≤ |s i - s j| := by
  by_cases h : S.offDiag.Nonempty
  · obtain ⟨p, hp, hmin⟩ :=
      S.offDiag.exists_min_image (fun p => |s p.1 - s p.2|) h
    obtain ⟨hp₁, hp₂, hpne⟩ := Finset.mem_offDiag.mp hp
    have hpos : 0 < |s p.1 - s p.2| :=
      abs_pos.mpr (sub_ne_zero.mpr fun heq => hpne (hs hp₁ hp₂ heq))
    refine ⟨|s p.1 - s p.2| / 2, half_pos hpos, fun i hi j hj hij => ?_⟩
    have hle := hmin (i, j) (Finset.mem_offDiag.mpr ⟨hi, hj, hij⟩)
    linarith
  · exact ⟨1, one_pos, fun i hi j hj hij =>
      (h ⟨(i, j), Finset.mem_offDiag.mpr ⟨hi, hj, hij⟩⟩).elim⟩

private theorem integrable_prod_ballEdgePoleKernel
    {ι W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (μ : Measure W) [IsAddHaarMeasure μ]
    (S : Finset ι) (s : ι → ℝ) (hs : Set.InjOn s S) (ℓ : ι → W →L[ℝ] ℝ)
    {R ε : ℝ} (hR : 0 < R) (hε : ε ^ 2 = 1) {b a : ℝ} (hba : b ≤ a) :
    Integrable (fun q => ∏ i ∈ S, ballEdgePoleKernel (ℓ i) (s i) R ε q)
      ((μ.restrict (closedBall 0 R)).prod (volume.restrict (Ioc b a))) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · let : IsFiniteMeasure (μ.restrict (closedBall 0 R)) :=
      isFiniteMeasure_restrict.mpr measure_closedBall_lt_top.ne
    simpa only [Finset.prod_empty] using
      (integrable_const (μ := (μ.restrict (closedBall 0 R)).prod
        (volume.restrict (Ioc b a))) (1 : ℝ))
  obtain ⟨δ, hδ, hgap⟩ := exists_pole_gap S s hs
  let K (i : ι) := ballEdgePoleKernel (ℓ i) (s i) R ε
  let B := max 1 δ⁻¹
  have hB : 1 ≤ B := le_max_left _ _
  have hK0 (i : ι) (q : W × ℝ) : 0 ≤ K i q := inv_nonneg.mpr (norm_nonneg _)
  have hKmeas (i : ι) : Measurable (K i) := by
    unfold K ballEdgePoleKernel
    fun_prop
  have hsum :=
    integrable_finsetSum S fun i _ => integrable_ballEdgePoleKernel μ (ℓ i) (s i) hR hε hba
  refine (hsum.const_mul (B ^ S.card)).mono'
    (Finset.measurable_fun_prod S (fun i _ => hKmeas i)).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  obtain ⟨i, hi, hmin⟩ := S.exists_min_image (fun i => |q.2 - s i|) hS
  have hrest (j : ι) (hj : j ∈ S.erase i) : K j q ≤ B := by
    obtain ⟨hji, hjS⟩ := Finset.mem_erase.mp hj
    have hjdist : δ ≤ |q.2 - s j| := by
      have htri := abs_sub_le (s i) q.2 (s j)
      rw [abs_sub_comm (s i) q.2] at htri
      linarith [hgap i hi j hjS hji.symm, hmin j hjS]
    have hnorm : |q.2 - s j| ≤
        ‖((q.2 - s j : ℝ) : ℂ) +
          ((ε * √(R ^ 2 - ‖q.1‖ ^ 2) - ℓ j q.1 : ℝ) : ℂ) * I‖ := by
      simpa only [Complex.add_re, ofReal_re, Complex.mul_re, ofReal_im, I_re, I_im,
        mul_zero, zero_mul, sub_zero, add_zero] using
        abs_re_le_norm (((q.2 - s j : ℝ) : ℂ) +
          ((ε * √(R ^ 2 - ‖q.1‖ ^ 2) - ℓ j q.1 : ℝ) : ℂ) * I)
    exact (inv_anti₀ hδ (hjdist.trans hnorm)).trans (le_max_right _ _)
  have hprod : ∏ j ∈ S.erase i, K j q ≤ B ^ S.card := by
    calc
      _ ≤ ∏ _j ∈ S.erase i, B := Finset.prod_le_prod₀ (fun j _ => hK0 j q) hrest
      _ = B ^ (S.erase i).card := Finset.prod_const _
      _ ≤ B ^ S.card := pow_le_pow_right₀ hB (Finset.card_le_card (Finset.erase_subset _ _))
  have hBpow : 0 ≤ B ^ S.card := pow_nonneg (zero_le_one.trans hB) _
  change ‖∏ j ∈ S, K j q‖ ≤ B ^ S.card * ∑ j ∈ S, K j q
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun j _ => hK0 j q),
    ← S.prod_erase_mul (fun j => K j q) hi]
  exact (mul_le_mul_of_nonneg_right hprod (hK0 i q)).trans
    (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hK0 j q) hi) hBpow)

variable {k : ℕ} {m d : Fin k → ℕ}

/-- The point with real coordinate `q.2` on the horizontal edge of sign `ε`
above the transverse vector `q.1`. -/
def singletonHorizontalEdgePoint {u : IntervalCentreEuclideanSpace m d} (R ε : ℝ)
    (q : (ℝ ∙ u)ᗮ × ℝ) : ℂ :=
  (q.2 : ℂ) + (ε * √(R ^ 2 - ‖q.1‖ ^ 2) : ℝ) * I

/-- A bounded measurable numerator divided by the product of the original
singleton crossing factors is jointly integrable on either horizontal edge. -/
theorem integrable_singletonHorizontalEdge (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    {t : Fin k} (ht : m t = 1) {u : IntervalCentreEuclideanSpace m d} {c : ℝ} (hc : c ≠ 0)
    (hdir : ∀ h ≠ t, intervalCentreDifference hm t h u = c)
    (S : Finset (Fin k)) (htS : t ∉ S) (hsep : Set.InjOn x.val S)
    (hclose : ∀ i ∈ S, ∀ j ∈ S, |x.val i - x.val j| < 1 / 2)
    {R : ℝ} (hR : 0 < R) {b a : ℝ} (hba : b ≤ a) {ε : ℝ} (hε : ε ^ 2 = 1)
    (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) (C : ℝ) :
    let ζ := singletonHorizontalEdgePoint (u := u) R ε
    let μ := (volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)).prod
      (volume.restrict (Ioc b a))
    Measurable (fun q => g q.1 (ζ q)) →
    (∀ᵐ q ∂μ, ‖g q.1 (ζ q)‖ ≤ C) →
    Integrable (fun q => g q.1 (ζ q) /
      ∏ j ∈ S, singletonLineFactor hm x u t j q.1 (ζ q)) μ := by
  intro ζ μ hg hbound
  let V := (ℝ ∙ u)ᗮ
  let normedV : NormedSpace ℝ V := Submodule.normedSpace (𝕜 := ℝ) V
  let P (j : Fin k) (w : (ℝ ∙ u)ᗮ) := singletonLinePole hm x t c j w
  let s (j : Fin k) := (P j 0).re
  let ℓ (j : Fin k) : (ℝ ∙ u)ᗮ →L[ℝ] ℝ :=
    (-c⁻¹) • (intervalCentreDifference hm t j).comp ((ℝ ∙ u)ᗮ).subtypeL
  let D (j : Fin k) (q : (ℝ ∙ u)ᗮ × ℝ) := singletonLineFactor hm x u t j q.1 (ζ q)
  let K (j : Fin k) := @ballEdgePoleKernel V _ normedV (ℓ j) (s j) R ε
  have hs : Set.InjOn s S := by
    intro i hi j hj heq
    apply singletonLinePole_injOn_of_close hm x t hc S hsep hclose 0 hi hj
    exact Complex.ext heq (by simp [singletonLinePole_im])
  have hfactor (j : Fin k) (hj : j ∈ S) (q : (ℝ ∙ u)ᗮ × ℝ) :
      D j q = (c : ℂ) * (ζ q - P j q.1) :=
    singletonLineFactor_eq_mul_sub hm x u ht hc (hdir j (ne_of_mem_of_not_mem hj htS))
      q.1 (ζ q)
  have hD (j : Fin k) (hj : j ∈ S) : Measurable (D j) := by
    simp only [show D j = fun q => (c : ℂ) * (ζ q - P j q.1) from funext (hfactor j hj)]
    apply Continuous.measurable
    unfold ζ singletonHorizontalEdgePoint P singletonLinePole
    fun_prop
  have him (j : Fin k) (w : (ℝ ∙ u)ᗮ) : (P j w).im = ℓ j w := by
    simp [P, ℓ, singletonLinePole_im, div_eq_mul_inv, mul_comm]
  have hK (j : Fin k) (q : (ℝ ∙ u)ᗮ × ℝ) : ‖ζ q - P j q.1‖⁻¹ = K j q := by
    have hz : ζ q - P j q.1 =
        ((q.2 - s j : ℝ) : ℂ) +
          ((ε * √(R ^ 2 - ‖q.1‖ ^ 2) - ℓ j q.1 : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [ζ, singletonHorizontalEdgePoint, P, s, singletonLinePole_re]
      · simp [ζ, singletonHorizontalEdgePoint, him]
    rw [hz]
    rfl
  have hprod : Integrable (fun q => ∏ j ∈ S, K j q) μ :=
    @integrable_prod_ballEdgePoleKernel (Fin k) V _ normedV _ _ _ volume _ S s hs ℓ
      R ε hR hε b a hba
  refine ((hprod.const_mul (|c|⁻¹ ^ S.card)).const_mul C).mono'
    (hg.div (Finset.measurable_fun_prod S hD)).aestronglyMeasurable ?_
  filter_upwards [hbound] with q hq
  have hinv : (∏ j ∈ S, ‖D j q‖)⁻¹ = |c|⁻¹ ^ S.card * ∏ j ∈ S, K j q := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    rw [hfactor j hj, norm_mul, mul_inv, Complex.norm_real, Real.norm_eq_abs, hK]
  change ‖g q.1 (ζ q) / ∏ j ∈ S, D j q‖ ≤ C * (|c|⁻¹ ^ S.card * ∏ j ∈ S, K j q)
  rw [norm_div, norm_prod, div_eq_mul_inv, hinv]
  exact mul_le_mul_of_nonneg_right hq
    (mul_nonneg (pow_nonneg (inv_nonneg.mpr (abs_nonneg c)) _)
      (Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (norm_nonneg _)))

/-- Dividing the edge integrand by the quadratic resolvent denominator gives
a holomorphic horizontal integral on the indicated right half-plane. -/
theorem differentiableOn_singletonHorizontalResolvent_of_bounded
    (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d) {t : Fin k} (ht : m t = 1)
    {u : IntervalCentreEuclideanSpace m d} (hu : ‖u‖ = 1) {c : ℝ} (hc : c ≠ 0)
    (hdir : ∀ h ≠ t, intervalCentreDifference hm t h u = c)
    (S : Finset (Fin k)) (htS : t ∉ S) (hsep : Set.InjOn x.val S)
    (hclose : ∀ i ∈ S, ∀ j ∈ S, |x.val i - x.val j| < 1 / 2)
    {R : ℝ} (hR : 0 < R) {b a : ℝ} (hba : b ≤ a) {ε : ℝ} (hε : ε ^ 2 = 1)
    (g : (ℝ ∙ u)ᗮ → ℂ → ℂ) (C : ℝ) :
    let ζ := singletonHorizontalEdgePoint (u := u) R ε
    let μ := (volume.restrict (closedBall (0 : (ℝ ∙ u)ᗮ) R)).prod
      (volume.restrict (Ioc b a))
    let B := (‖intervalCentreEuclideanEquiv m d hm x‖ + max |b| |a|) ^ 2 +
      (∑ i, ∑ j : Fin (m i), intervalExponent (m i) j ^ 2) - R ^ 2
    let F := fun (w : (ℝ ∙ u)ᗮ) z => g w z / ∏ j ∈ S, singletonLineFactor hm x u t j w z
    Measurable (fun q => g q.1 (ζ q)) →
    (∀ᵐ q ∂μ, ‖g q.1 (ζ q)‖ ≤ C) →
    DifferentiableOn ℂ (fun z =>
      ∫ w in closedBall (0 : (ℝ ∙ u)ᗮ) R,
        horizontalSegmentIntegral
          (fun v => F w v / (z - intervalLineQuadraticParameter hm x u w v)) b a
          (ε * √(R ^ 2 - ‖w‖ ^ 2))) {z | B < z.re} := by
  intro ζ μ B F hg hbound
  exact differentiableOn_singletonHorizontalResolvent hm x hu hR.le hba hε F
    (integrable_singletonHorizontalEdge hm x ht hc hdir S htS hsep hclose
      hR hba hε g C hg hbound)

end Langlands.Global.GeneralLinearResidual
