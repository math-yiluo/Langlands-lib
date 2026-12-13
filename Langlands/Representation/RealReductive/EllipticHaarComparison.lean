import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Representation.RealReductive.RhoCoverExponentialDerivatives

/-! # Haar measure comparisons for elliptic orbital integrals -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Metric Langlands.QuotientIntegration
open scoped ENNReal Topology

namespace Langlands.RealReductive

universe u v

/-- An open exponential homomorphism gives a uniform local integral bound in
translated coordinates. -/
theorem exists_translated_exp_bound {E : Type u} [NormedAddCommGroup E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E] (m : Measure E) [m.IsAddHaarMeasure]
    {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (e : E → H) (he : Continuous e) (ho : IsOpenMap e) (ha : ∀ a b, e (a + b) = e a * e b)
    (F : H → ℝ≥0∞) (hf : Measurable F) (hfin : (∫⁻ t, F t ∂μH) < ∞) :
    ∃ (U : Set E) (_ : U ∈ 𝓝 0) (C : ℝ≥0∞), C < ∞ ∧ ∀ x : H,
      (∫⁻ Y in U, F (x * e Y) ∂m) ≤ C := by
  let U := ball (0 : E) 1
  let V := closedBall (0 : E) 2
  let S := e '' U
  have hU : IsOpen U := isOpen_ball
  have hS : IsOpen S := ho U hU
  have hpos : μH S ≠ 0 := (hS.measure_pos μH
    ⟨_, mem_image_of_mem e (mem_ball_self one_pos)⟩).ne'
  have hV : IsCompact V := isCompact_closedBall _ _
  refine ⟨U, ball_mem_nhds _ one_pos, (μH S)⁻¹ * ((∫⁻ t, F t ∂μH) * m V),
    ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (pos_of_ne_zero hpos))
      (ENNReal.mul_lt_top hfin hV.measure_lt_top), fun x => ?_⟩
  let L := ∫⁻ Y in U, F (x * e Y) ∂m
  let T (t : H) (Y : E) := F (x * t * e Y)
  have hb (t : H) (ht : t ∈ S) : L ≤ ∫⁻ Y in V, T t Y ∂m := by
    obtain ⟨a,haU,rfl⟩ := ht
    unfold L
    rw [← lintegral_indicator hU.measurableSet, ← lintegral_add_left_eq_self _ a,
      ← lintegral_indicator hV.measurableSet]
    apply lintegral_mono
    intro Y
    by_cases h : a + Y ∈ U
    · have hY : Y ∈ V := by
        rw [show V = closedBall (0 : E) 2 from rfl, mem_closedBall, dist_zero_right]
        have h1 : ‖a‖ < 1 := by simpa only [U, mem_ball, dist_zero_right] using haU
        have h2 : ‖a + Y‖ < 1 := by simpa only [U, mem_ball, dist_zero_right] using h
        have h3 := norm_sub_le (a + Y) a
        rw [add_sub_cancel_left] at h3
        linarith
      simp only [indicator_of_mem h, indicator_of_mem hY, T, ha, mul_assoc, le_refl]
    · simp only [indicator_of_notMem h]
      exact bot_le
  have hm : Measurable (Function.uncurry T) := hf.comp
    (((continuous_const.mul continuous_fst).mul (he.comp continuous_snd)).measurable)
  calc
    L = (μH S)⁻¹ * ∫⁻ _t in S, L ∂μH := by
      rw [setLIntegral_const, mul_comm L, ← mul_assoc, ENNReal.inv_mul_cancel hpos
        (measure_ne_top _ _), one_mul]
    _ ≤ (μH S)⁻¹ * ∫⁻ t, ∫⁻ Y in V, T t Y ∂m ∂μH := by
      apply mul_le_mul_right
      exact (setLIntegral_mono' hS.measurableSet hb).trans (setLIntegral_le_lintegral _ _)
    _ = _ := by
      rw [lintegral_lintegral_swap hm.aemeasurable]
      have hi (Y : E) : (∫⁻ t, T t Y ∂μH) = ∫⁻ t, F t ∂μH := by
        rw [← lintegral_mul_right_eq_self F (e Y),
          ← lintegral_mul_left_eq_self (fun t => F (t * e Y)) x]
      simp only [hi, setLIntegral_const]

/-- The factor for passing a nonnegative function from a quotient by a compact
subgroup to the group with a compatible Haar measure. -/
theorem lintegral_compact_quotient {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
    [CompactSpace H] [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    {μ : Measure G} [μ.IsHaarMeasure] {μH : Measure H} [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    {ν : Measure (LeftQuotient H)} (hν : IsCompatible H μ μH ν)
    (F : LeftQuotient H → ℝ≥0∞) (hf : Measurable (fun g : G => F (Quotient.mk _ g))) :
    (∫⁻ q, F q ∂ν) = (μH univ)⁻¹ * ∫⁻ g : G, F (Quotient.mk _ g) ∂μ := by
  have hH : IsClosed (H : Set G) := (isCompact_iff_compactSpace.mpr
    (inferInstance : CompactSpace H)).isClosed
  have he (q : LeftQuotient H) :
      quotientAverageENNReal H μH (fun g => F (Quotient.mk _ g)) q = μH univ * F q := by
    obtain ⟨g,rfl⟩ := Quotient.exists_rep q
    rw [quotientAverageENNReal_mk]
    have heq (k : H) : (Quotient.mk _ (k.val * g) : LeftQuotient H) = Quotient.mk _ g := by
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      simp [mul_inv_rev]
    simp only [heq, lintegral_const, mul_comm]
  rw [hν.lintegral_eq_lintegral_quotientAverageENNReal hH _ hf]
  simp_rw [he]
  rw [lintegral_const_mul' _ _ (measure_ne_top _ _), ← mul_assoc,
    ENNReal.inv_mul_cancel ((isOpen_univ.measure_pos μH univ_nonempty).ne') (measure_ne_top _ _), one_mul]

end Langlands.RealReductive
