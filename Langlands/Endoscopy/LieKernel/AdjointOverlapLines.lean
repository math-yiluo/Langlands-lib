import Batteries.Tactic.OpenPrivate
import Langlands.Analysis.Local.HomogeneousPolynomialLine
import Langlands.Analysis.Local.PolynomialSublevelMeasure
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Geometric decay by averaging over line segments -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.AdjointOverlap

open MeasureTheory Metric Filter Set _root_.Topology Polynomial Langlands.Analysis
open scoped ENNReal

universe u v w

open private linePolynomial eval_linePolynomial linePolynomial_top from
  Langlands.Analysis.Local.HomogeneousPolynomialLine

/-- Restrict along a specified direction with nonzero top form. -/
theorem line {F : Type u} [Field F] {ι : Type w} {p : MvPolynomial ι F} {d : ℕ}
    (hp : p.IsHomogeneous d) (x v : ι → F) (hv : MvPolynomial.eval v p ≠ 0) :
    ∃ q : F[X], q.natDegree = d ∧ q.leadingCoeff = MvPolynomial.eval v p ∧
      ∀ t, q.eval t = MvPolynomial.eval (x + t • v) p := by
  let q := linePolynomial p x v
  obtain ⟨hd, hc⟩ := linePolynomial_top p hp x v
  have hq : q.natDegree = d := le_antisymm hd (le_of_not_gt fun h =>
    hv (hc.symm.trans (coeff_eq_zero_of_natDegree_lt h)))
  refine ⟨q, hq, ?_, fun t => ?_⟩
  · rw [leadingCoeff, hq]
    exact hc
  · exact eval_linePolynomial p x v t

variable {F : Type u} [NontriviallyNormedField F] [IsUltrametricDist F]
  [MeasurableSpace F] [BorelSpace F]

/-- A common decay rate for restrictions of fixed degree with leading
coefficient bounded away from zero, allowing a constant in the threshold. -/
theorem line_decay (μ : Measure F) [μ.IsAddHaarMeasure] (d : ℕ)
    {a : F} (ha : 0 < ‖a‖) (ha' : ‖a‖ < 1) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ A ρ : ℝ, 0 < A ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ n : ℕ, ∀ p : F[X], p.natDegree = d →
      c ≤ ‖p.leadingCoeff‖ →
      μ ({t | ‖p.eval t‖ ≤ C * ‖a‖ ^ n} ∩ closedBall (0 : F) 1) ≤
        ENNReal.ofReal (A * ρ ^ n) * μ (closedBall (0 : F) 1) := by
  have ht : Tendsto (fun n : ℕ => C * ‖a‖ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha').const_mul C
  obtain ⟨N, hN⟩ := (ht.eventually (gt_mem_nhds hc)).exists
  let k := d + 1
  have hk : 0 < k := Nat.succ_pos _
  let ρ := (2 : ℝ)⁻¹ ^ ((k : ℝ)⁻¹)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρ1 : ρ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hρk : ρ ^ k = (2 : ℝ)⁻¹ := Real.rpow_inv_natCast_pow (by norm_num) hk.ne'
  let A := ((d : ℝ) + 1) / ρ ^ (N + k)
  refine ⟨A, ρ, by unfold A; positivity, hρ, hρ1, fun n p hp hlead => ?_⟩
  have hA (m : ℕ) (hm : n ≤ N + k + k * m) :
      ((d : ℝ) + 1) * (2 : ℝ)⁻¹ ^ m ≤ A * ρ ^ n := by
    rw [← hρk, ← pow_mul]
    unfold A
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc
      _ = ((d : ℝ) + 1) * ρ ^ (N + k + k * m) := by rw [pow_add ρ (N + k)]; ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ.le hρ1.le hm) (by positivity)
  by_cases hn : N ≤ n
  · let m := (n - N) / k
    have hm : m * d ≤ n - N := (Nat.mul_le_mul_left m (Nat.le_succ d)).trans
      (Nat.div_mul_le_self _ _)
    have hmn : n ≤ N + k + k * m := by
      have hmod := Nat.mod_add_div (n - N) k
      have hlt := Nat.mod_lt (n - N) hk
      unfold m
      omega
    have he : C * ‖a‖ ^ n < ‖p.leadingCoeff‖ * (‖a‖ ^ m) ^ p.natDegree := by
      rw [hp, ← pow_mul]
      calc
        _ ≤ C * ‖a‖ ^ (N + m * d) := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one ha.le ha'.le (by omega)) hC.le
        _ = C * ‖a‖ ^ N * ‖a‖ ^ (m * d) := by rw [pow_add, mul_assoc]
        _ < _ := mul_lt_mul_of_pos_right (lt_of_lt_of_le hN hlead) (pow_pos ha _)
    have hp0 : p ≠ 0 := by
      rintro rfl
      simp at hlead
      exact hc.not_ge hlead
    refine (measure_mono inter_subset_left).trans
      ((Langlands.Analysis.polynomialSublevelMeasure μ a ha ha' p hp0 m _ he).trans ?_)
    rw [hp, ← mul_assoc]
    apply mul_le_mul_left
    have h : (d : ℝ) * (2 : ℝ)⁻¹ ^ m ≤ A * ρ ^ n :=
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)).trans (hA m hmn)
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg (α := ℝ) d), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (show (0 : ℝ) ≤ 2⁻¹ by norm_num),
      ENNReal.ofReal_inv_of_pos (show (0 : ℝ) < 2 by norm_num), ENNReal.ofReal_ofNat]
      using ENNReal.ofReal_le_ofReal h
  · refine (measure_mono inter_subset_right).trans ?_
    have hb : 1 ≤ A * ρ ^ n := by
      have h := hA 0 (by omega)
      rw [pow_zero, mul_one] at h
      exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans h
    exact le_mul_of_one_le_left' (by simpa using ENNReal.ofReal_le_ofReal hb)

variable {V : Type v} [AddCommGroup V] [Module F V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul F V] [MeasurableSpace V] [BorelSpace V]

/-- Average over a unit segment contained in the translation stabilizer of `S`.
The fraction of `S` in `T` is no larger than the maximal fraction on a line. -/
theorem average [ProperSpace F] [SecondCountableTopology V]
    (μ : Measure F) [μ.IsAddHaarMeasure] (dx : Measure V) [dx.IsAddHaarMeasure]
    {S T : Set V} (hS : MeasurableSet S) (hfin : dx S ≠ ∞) (hT : MeasurableSet T)
    (v : V) (hstab : ∀ t ∈ closedBall (0 : F) 1, ∀ x : V, x + t • v ∈ S → x ∈ S)
    (r : ℝ≥0∞) (hline : ∀ x : V,
      μ ({t | x + t • v ∈ T} ∩ closedBall (0 : F) 1) ≤ r * μ (closedBall (0 : F) 1)) :
    dx (T ∩ S) ≤ r * dx S := by
  let I := closedBall (0 : F) 1
  have hI : IsCompact I := isCompact_closedBall _ _
  have hIo : IsOpen I := IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  have hInz : μ I ≠ 0 := hIo.measure_ne_zero μ ⟨0, mem_closedBall_self zero_le_one⟩
  have : IsFiniteMeasure (dx.restrict S) := isFiniteMeasure_restrict.mpr hfin
  have : IsFiniteMeasure (μ.restrict I) := isFiniteMeasure_restrict.mpr hI.measure_ne_top
  let f := T.indicator (fun _ => (1 : ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator hT
  have htrans (t : F) (ht : t ∈ I) : dx (T ∩ S) ≤ ∫⁻ x in S, f (x + t • v) ∂dx := by
    let R (x : V) := x + t • v
    have hR : MeasurePreserving R dx dx := measurePreserving_add_right dx (t • v)
    have hsub : R ⁻¹' S ⊆ S := fun x hx => hstab t ht x hx
    have he : dx (T ∩ S) = ∫⁻ x in S, f x ∂dx := by
      unfold f
      rw [lintegral_indicator_const hT, one_mul, Measure.restrict_apply hT]
    rw [he, ← hR.setLIntegral_comp_preimage hS hf]
    exact lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl
  have hm : Measurable (fun z : V × F => f (z.1 + z.2 • v)) :=
    hf.comp (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  refine (ENNReal.mul_le_mul_iff_left hInz hI.measure_ne_top).mp ?_
  calc
    dx (T ∩ S) * μ I = ∫⁻ _ in I, dx (T ∩ S) ∂μ := (setLIntegral_const I _).symm
    _ ≤ ∫⁻ t in I, ∫⁻ x in S, f (x + t • v) ∂dx ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hIo.measurableSet] with t ht using htrans t ht
    _ = ∫⁻ x in S, ∫⁻ t in I, f (x + t • v) ∂μ ∂dx := (lintegral_lintegral_swap hm.aemeasurable).symm
    _ ≤ ∫⁻ _ in S, r * μ I ∂dx := by
      apply lintegral_mono
      intro x
      have hm' : Measurable fun t : F => x + t • v := by fun_prop
      change (∫⁻ t in I, f (x + t • v) ∂μ) ≤ r * μ I
      unfold f
      rw [lintegral_indicator_const_comp hm' hT, one_mul, Measure.restrict_apply (hT.preimage hm')]
      exact hline x
    _ = r * dx S * μ I := by rw [setLIntegral_const, mul_right_comm]

/-- Uniform decay of the relative measure in any measurable set stable
under a segment with a common lower bound for the top form. -/
theorem fraction [ProperSpace F] [SecondCountableTopology V]
    (dx : Measure V) [dx.IsAddHaarMeasure] {ι : Type w} (e : V ≃ₗ[F] (ι → F))
    {p : MvPolynomial ι F} {d : ℕ} (hp : p.IsHomogeneous d)
    {a : F} (ha : 0 < ‖a‖) (ha' : ‖a‖ < 1) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ A ρ : ℝ, 0 < A ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (n : ℕ) (S T : Set V), MeasurableSet S →
      dx S ≠ ∞ → MeasurableSet T → (∀ z ∈ T, ‖MvPolynomial.eval (e z) p‖ ≤ C * ‖a‖ ^ n) →
      ∀ v : V, c ≤ ‖MvPolynomial.eval (e v) p‖ →
      (∀ t ∈ closedBall (0 : F) 1, ∀ x : V, x + t • v ∈ S → x ∈ S) →
      dx.real (T ∩ S) ≤ A * ρ ^ n * dx.real S := by
  let μ : Measure F := Measure.addHaar
  have : μ.IsAddHaarMeasure := by unfold μ; infer_instance
  obtain ⟨A, ρ, hA, hρ, hρ1, h⟩ := line_decay μ d ha ha' hc hC
  refine ⟨A, ρ, hA, hρ, hρ1, fun n S T hS hf hT hsub v hv hstab => ?_⟩
  have hb : dx (T ∩ S) ≤ ENNReal.ofReal (A * ρ ^ n) * dx S := by
    refine average μ dx hS hf hT v hstab _ (fun x => ?_)
    obtain ⟨q, hq, hl, he⟩ := line hp (e x) (e v) (norm_pos_iff.mp (hc.trans_le hv))
    refine (measure_mono ?_).trans (h n q hq (by rwa [hl]))
    intro t ht
    refine ⟨?_, ht.2⟩
    change ‖q.eval t‖ ≤ _
    rw [he, ← map_smul, ← map_add]
    exact hsub _ ht.1
  have hfin : ENNReal.ofReal (A * ρ ^ n) * dx S ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf
  simpa only [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (show 0 ≤ A * ρ ^ n by positivity)] using ENNReal.toReal_mono hfin hb

end Langlands.Endoscopy.LieKernel.AdjointOverlap
