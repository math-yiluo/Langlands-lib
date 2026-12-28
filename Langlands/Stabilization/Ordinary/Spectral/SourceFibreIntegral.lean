import Langlands.Stabilization.Ordinary.Spectral.SourceFibre
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # The product measure on a split source height fibre -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open MeasureTheory
open scoped SchwartzMap

namespace Langlands.Stabilization.Ordinary.Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Integral

variable {I K : Type*} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
  [NormedAddCommGroup K] [MeasurableSpace K] [BorelSpace K]
  (m : Measure K) [IsLocallyFiniteMeasure m] [SFinite m]
  {f : E × K → ℂ} (hf : Continuous f) (hK : HasCompactSupport f)
  {c : I → ℂ} (hc : Summable (fun i => ‖c i‖)) (y : I → E)

omit [NormedSpace ℝ E] in
include hf hK hc in
theorem integrable_split_fibre :
    Integrable (fun p : I × K => c p.1 * f (y p.1, p.2)) (Measure.count.prod m) := by
  have hs : IsCompact (Prod.snd '' tsupport f) := hK.isCompact.image continuous_snd
  have hi (i : I) : Integrable (fun k => c i * f (y i, k)) m := by
    refine (continuous_const.mul (hf.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport ?_
    apply HasCompactSupport.of_support_subset_isCompact hs
    intro k hk
    exact ⟨(y i, k), subset_tsupport f (right_ne_zero_of_mul hk), rfl⟩
  have hm : Measurable (fun p : I × K => c p.1 * f (y p.1, p.2)) := by
    apply measurable_from_prod_countable_right
    intro i
    exact (show Continuous (fun k : K => c i * f (y i, k)) from
      continuous_const.mul (hf.comp (continuous_const.prodMk continuous_id))).measurable
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨ae_of_all _ hi, integrable_count_iff.mpr ?_⟩
  obtain ⟨C, hC⟩ := hf.bounded_above_of_compact_support hK
  let b := (Prod.snd '' tsupport f).indicator (fun _ => C)
  have hb : Integrable b m := (integrableOn_const hs.measure_ne_top).integrable_indicator hs.measurableSet
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) ?_ (hc.mul_right (∫ k, b k ∂m))
  intro i
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), ← integral_const_mul]
  refine integral_mono (hi i).norm (hb.const_mul _) fun k => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  by_cases hk : k ∈ Prod.snd '' tsupport f
  · rw [show b k = C from Set.indicator_of_mem hk _]
    exact hC _
  · have h : f (y i, k) = 0 := by
      by_contra hn
      exact hk ⟨(y i, k), subset_tsupport f hn, rfl⟩
    rw [h, norm_zero, show b k = 0 from Set.indicator_of_notMem hk _]

end Integral

namespace SourceFibre

variable (A : SourceFibre E)

/-- The discrete coordinates with nonzero away weight. -/
abbrev sheets := sourceQuotient A.M A.Z × ↥(Function.support A.away.c)

theorem sheets_countable : Countable A.sheets := by
  let _ := valuationLattice_discrete A.M
  let _ : Countable (valuationLattice A.M.G) := countable_of_Lindelof_of_discrete
  let _ : Countable (sourceQuotient A.M A.Z) :=
    Function.Surjective.countable (f := fun l : valuationLattice A.M.G => QuotientAddGroup.mk l)
      QuotientAddGroup.mk_surjective
  let _ := A.away.finite.to_subtype
  unfold sheets
  infer_instance

def integrand (w : E) (p : A.sheets × A.away.K) : ℂ :=
  A.coeff p.1.1 * A.away.c p.1.2.val * A.away.f (w - A.z p.1.1 - A.away.p p.1.2.val, p.2)

variable [MeasurableSpace A.sheets] [MeasurableSingletonClass A.sheets] [SFinite A.away.μ]
  (h : A.coeff ∈ rapidSequences (sourceQuotient A.M A.Z))

include h in
theorem integrable (w : E) : Integrable (A.integrand w) (Measure.count.prod A.away.μ) := by
  let _ := A.sheets_countable
  let _ := A.away.finite.fintype
  let _ := valuationLattice_discrete A.M
  have hs : Summable (fun x => ‖A.coeff x‖) := by simpa only [pow_zero, mul_one] using quotient_moments h 0
  apply integrable_split_fibre (c := fun p : A.sheets => A.coeff p.1 * A.away.c p.2.val)
    A.away.μ A.away.smooth.continuous A.away.compact _ (fun p => w - A.z p.1 - A.away.p p.2.val)
  simp only [norm_mul]
  exact hs.mul_of_nonneg (hasSum_fintype (fun j : Function.support A.away.c =>
    ‖A.away.c j.val‖)).summable (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)

include h in
theorem integral_eq_value (w : E) :
    ∫ p, A.integrand w p ∂(Measure.count.prod A.away.μ) = A.value w := by
  let _ := A.sheets_countable
  have hi := A.integrable h w
  have ht := hi.integral_prod_left
  have hs : Summable (fun q : A.sheets => ∫ k, A.integrand w (q,k) ∂A.away.μ) :=
    (integrable_count_iff.mp ht).of_norm
  rw [integral_prod _ hi, integral_countable ht]
  simp only [measureReal_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [hs.tsum_prod]
  apply tsum_congr
  intro x
  unfold HeightFibre.profile
  rw [← tsum_mul_left]
  simp only [integrand, integral_const_mul, mul_assoc]
  refine tsum_subtype_eq_of_support_subset (s := Function.support A.away.c)
    (f := fun j => A.coeff x * (A.away.c j * ∫ k, A.away.f (w - A.z x - A.away.p j, k) ∂A.away.μ)) ?_
  intro j hj
  by_contra hn
  have hz : A.away.c j = 0 := not_ne_iff.mp hn
  exact hj (by simp [hz])

include h in
theorem integral_schwartz :
    ∃ g : 𝓢(E, ℂ), ∀ w, g w = ∫ p, A.integrand w p ∂(Measure.count.prod A.away.μ) := by
  obtain ⟨g,hg⟩ := A.schwartz h
  exact ⟨g, fun w => (hg w).trans (A.integral_eq_value h w).symm⟩

end SourceFibre

end Langlands.Stabilization.Ordinary.Spectral
