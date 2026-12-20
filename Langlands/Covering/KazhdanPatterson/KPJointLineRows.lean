import Langlands.Covering.KazhdanPatterson.KPJointCellRows
import Langlands.Covering.KazhdanPatterson.KPRankTwoLineFourier
import Langlands.Covering.KazhdanPatterson.KPRankTwoPoleIntegral
import Mathlib.MeasureTheory.Function.Holder

/-! # Mixed word multipliers and the cutoff of a spectral pairing -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Filter Topology
open scoped ComplexConjugate InnerProductSpace ENNReal
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Analysis.OperatorIdeals KernelDiagonal
open private integral_sq_norm_L2 from Langlands.Analysis.TraceClassKernelDiagonalProof

variable {I W : Type} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {v : I → ℝ → W → Pair}
local notation "Words" => List (W × ℕ × ℤ)
local notation "σ" => (Measure.count.prod volume : Measure (I × ℝ))
local notation "H" => Lp ℂ 2 σ

theorem integral_count_lines {f : I × ℝ → ℂ} (hf : Integrable f σ) :
    (∫ y, f y ∂σ) = lineSum (fun i t => f (i,t)) := by
  rw [integral_prod _ hf, integral_countable hf.integral_prod_left]
  simp [lineSum, measureReal_def]

variable (hv : ∀ i w, UnitaryLine fun t => v i t w)
include hv in
theorem unitaryLine_word_measurable (l : Words) :
    Measurable fun y : I × ℝ => word l (v y.1 y.2) := by
  obtain ⟨_,hc,_⟩ := unitaryLine_word_bound hv l
  exact measurable_from_prod_countable_right fun i => (hc i).measurable

include hv in
theorem unitaryLine_word_memLp (l : Words) :
    MemLp (fun y : I × ℝ => word l (v y.1 y.2)) ∞ σ := by
  obtain ⟨C,_,hC⟩ := unitaryLine_word_bound hv l
  exact memLp_top_of_bound (unitaryLine_word_measurable hv l).aestronglyMeasurable C
    (ae_of_all _ fun y => hC y.1 y.2)

/-- Multiplication on the spectral Hilbert space with counting measure on the
indices and Lebesgue measure on each real line. -/
def unitaryWordMultiplier (l : Words) : H →L[ℂ] H :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL σ ∞ 2 2 ((unitaryLine_word_memLp hv l).toLp _)

theorem unitaryWordMultiplier_apply (l : Words) (a : H) :
    ⇑(unitaryWordMultiplier hv l a) =ᵐ[σ] fun y => word l (v y.1 y.2) * a y := by
  let w := (unitaryLine_word_memLp hv l).toLp _
  refine ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) w a).trans ?_
  filter_upwards [(unitaryLine_word_memLp hv l).coeFn_toLp] with y hy
  exact congrArg (· * a y) hy

@[simp] theorem unitaryWordMultiplier_nil : unitaryWordMultiplier hv [] = 1 := by
  ext1 a
  apply Lp.ext
  filter_upwards [unitaryWordMultiplier_apply hv [] a] with y hy
  rw [hy, show word [] (v y.1 y.2) = 1 from rfl, one_mul]
  rfl

theorem unitaryWordMultiplier_append (l r : Words) :
    unitaryWordMultiplier hv (l ++ r) = unitaryWordMultiplier hv l * unitaryWordMultiplier hv r := by
  ext1 a
  apply Lp.ext
  filter_upwards [unitaryWordMultiplier_apply hv (l ++ r) a,
    unitaryWordMultiplier_apply hv l (unitaryWordMultiplier hv r a),
    unitaryWordMultiplier_apply hv r a] with y hy hl hr
  change _ = (unitaryWordMultiplier hv l (unitaryWordMultiplier hv r a)) y
  rw [hy, hl, hr, ← mul_assoc]
  simp only [word, List.map_append, List.prod_append]


variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : X × I × ℝ → ℂ} {a b : X → Lp ℂ 2 (Measure.count.prod volume : Measure (I × ℝ))}

omit [MeasurableSingletonClass I] in
/-- Absolute convergence of the mixed product on the cutoff follows from the
two square masses on that cutoff. -/
theorem integrable_line_product (ha : MemLp a 2 μ) (hb : MemLp b 2 μ)
    (hp : AEStronglyMeasurable p (μ.prod σ))
    (he : ∀ᵐ x ∂μ, ∀ᵐ y ∂σ, p (x,y) = b x y * conj (a x y)) : Integrable p (μ.prod σ) := by
  refine (integrable_prod_iff hp).2 ⟨?_,?_⟩
  · filter_upwards [he] with x hx
    exact (L2.integrable_inner (𝕜 := ℂ) (a x) (b x)).congr (hx.mono fun y hy =>
      (RCLike.inner_apply _ _).trans hy.symm)
  · refine ((hb.norm.integrable_sq.add ha.norm.integrable_sq).div_const 2).mono'
      hp.norm.integral_prod_right' ?_
    filter_upwards [he] with x hx
    have h₁ := (Lp.memLp (b x)).norm.integrable_sq
    have h₂ := (Lp.memLp (a x)).norm.integrable_sq
    have hi := (L2.integrable_inner (𝕜 := ℂ) (a x) (b x)).congr
      (hx.mono fun y hy => (RCLike.inner_apply _ _).trans hy.symm)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    refine le_trans (integral_mono_ae hi.norm ((h₁.add h₂).div_const 2) ?_) ?_
    · filter_upwards [hx] with y hy
      rw [hy]
      exact norm_mul_conj_le_energy _ _
    · simp only [Pi.add_apply, integral_div, integral_add h₁ h₂, integral_sq_norm_L2, le_refl]

include hv in
theorem integrable_word_product (l : Words) (hp : Integrable p (μ.prod σ)) :
    Integrable (fun z : X × I × ℝ => word l (v z.2.1 z.2.2) * p z) (μ.prod σ) := by
  obtain ⟨C,_,hC⟩ := unitaryLine_word_bound hv l
  exact hp.bdd_mul ((unitaryLine_word_measurable hv l).comp measurable_snd).aestronglyMeasurable
    (c := C) (ae_of_all _ fun z => hC z.2.1 z.2.2)

include hv in
theorem integral_word_product [SFinite μ] (l : Words) (hp : Integrable p (μ.prod σ)) :
    (∫ z : X × I × ℝ, word l (v z.2.1 z.2.2) * p z ∂μ.prod σ) =
      lineSum (fun i t => word l (v i t) * ∫ x, p (x,i,t) ∂μ) := by
  have h := integrable_word_product hv l hp
  rw [integral_prod_symm _ h, integral_count_lines h.integral_prod_right]
  simp only [integral_const_mul]

variable [TopologicalSpace X] [SecondCountableTopology X] [BorelSpace X] [IsFiniteMeasure μ]

/-- A single mixed product suffices for all word insertions. Only the rows on
`D` need square-integrable norms. -/
theorem PeriodCells.integral_diagonal_line (B : PeriodCells X)
    {A C : Lp ℂ 2 μ →L[ℂ] H} (hA : HasLocalRow A a) (hC : HasLocalRow C b)
    {D : Set X} (ha : MemLp a 2 (μ.restrict D)) (hb : MemLp b 2 (μ.restrict D))
    (hp : AEStronglyMeasurable p ((μ.restrict D).prod σ))
    (he : ∀ᵐ x ∂μ.restrict D, ∀ᵐ y ∂σ, p (x,y) = b x y * conj (a x y))
    (l : Words) {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (ht : ∀ z, inner ℂ z (T z) = inner ℂ (A z) (unitaryWordMultiplier hv l (C z))) :
    (∫ x in D, B.diagonal T x ∂μ) =
      lineSum (fun i t => word l (v i t) * ∫ x in D, p (x,i,t) ∂μ) := by
  have hi := integrable_line_product ha hb hp he
  rw [← integral_word_product hv l hi, integral_prod _ (integrable_word_product hv l hi)]
  have hdiag := B.diagonal_of_pairing hA hC (p := fun w => inner ℂ w.1 (unitaryWordMultiplier hv l w.2))
    (continuous_fst.inner ((unitaryWordMultiplier hv l).continuous.comp continuous_snd)) ht
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hdiag,he] with x hx hex
  rw [hx, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hex, unitaryWordMultiplier_apply hv l (b x)] with y hxy hy
  rw [RCLike.inner_apply, hy, hxy, mul_assoc]

end Langlands.KazhdanPatterson.RankTwoMoments
