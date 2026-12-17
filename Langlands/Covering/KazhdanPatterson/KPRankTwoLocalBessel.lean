import Langlands.Global.LeftCosetLocalMeasure
import Langlands.Global.AdelicInducedInnerProductIntegrable

noncomputable section
open MeasureTheory Set Filter Langlands.Global Langlands.Global.LeftCosetSpace
open scoped Classical ENNReal Topology ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Langlands.KazhdanPatterson.RankTwoMoments

variable {I : Type*} {X : Type*} [MeasurableSpace X] {μ : Measure X} {v : I → X → ℂ}

/-- Orthonormality tested against a common weight. -/
def WeightedGram (μ : Measure X) (v : I → X → ℂ) (w : X → ℝ) : Prop :=
  ∀ i j, Integrable (fun x => (w x : ℂ) * v i x * conj (v j x)) μ ∧
    (∫ x, (w x : ℂ) * v i x * conj (v j x) ∂μ) = if i = j then 1 else 0

private theorem weightedGram_sum {w : X → ℝ} (hw : ∀ x, 0 ≤ w x)
    (h : WeightedGram μ v w) (s : Finset I) (c : I → ℂ) :
    (∫⁻ x, ENNReal.ofReal (w x * ‖∑ i ∈ s, c i * v i x‖ ^ 2) ∂μ) =
      ENNReal.ofReal (∑ i ∈ s, ‖c i‖ ^ 2) := by
  let f (i j : I) (x : X) := (c i * conj (c j)) * ((w x : ℂ) * v i x * conj (v j x))
  let u (x : X) := w x * ‖∑ i ∈ s, c i * v i x‖ ^ 2
  have he : (fun x => (u x : ℂ)) = (fun x => ∑ i ∈ s, ∑ j ∈ s, f i j x) := by
    funext x
    simp only [u, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum,
      Finset.sum_mul, Finset.mul_sum, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    ring
  have hi (i j : I) : Integrable (f i j) μ := (h i j).1.const_mul _
  have hu : Integrable u μ := by
    have hu' : Integrable (fun x => (u x : ℂ)) μ := by
      rw [he]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j
    simpa using hu'.re
  rw [← ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ fun x =>
    mul_nonneg (hw x) (sq_nonneg _))]
  congr 1
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, he, integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ fun j _ => hi i j), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i hi' => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j), Finset.sum_eq_single_of_mem i hi']
  · simp only [f, integral_const_mul, (h i i).2, ite_true, mul_one, Complex.mul_conj',
      Complex.ofReal_pow]
  · intro j _ hne
    simp [f, integral_const_mul, (h i j).2, Ne.symm hne]

/-- A uniform bound on compact sets for the synthesis map on finite coefficient vectors. -/
def LocalBessel [TopologicalSpace X] (μ : Measure X) (v : I → X → ℂ) : Prop :=
  (∀ i, Continuous (v i)) ∧ ∀ C : Set X, IsCompact C → ∃ B : ℝ, 0 ≤ B ∧
    ∀ (s : Finset I) (c : I → ℂ), (∫ x in C, ‖∑ i ∈ s, c i * v i x‖ ^ 2 ∂μ) ≤
      B * ∑ i ∈ s, ‖c i‖ ^ 2

section Quotient
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (Γ : Subgroup G) (hΓ : IsDiscrete (Γ : Set G))
  (ν : Measure G) [ν.IsMulLeftInvariant] {φ : I → G → ℂ}

/-- A weighted quotient bound on a patch with injective projection. -/
private theorem patch_le_of_weightedGram (hφ : ∀ i, Continuous (φ i))
    (hinv : ∀ i, ∀ d ∈ Γ, ∀ x, φ i (d * x) = φ i x)
    {w : G → ℝ} (hw : Continuous w) (hw₀ : ∀ x, 0 ≤ w x)
    (hwinv : ∀ d ∈ Γ, ∀ x, w (d * x) = w x)
    (h : WeightedGram (discreteQuotientMeasure Γ hΓ ν) (fun i q => φ i q.out) (fun q => w q.out))
    {t : Set G} (ht : MeasurableSet t) (hinj : t.InjOn (mk Γ))
    {a : ℝ} (ha : 0 < a) (hle : ∀ x ∈ t, a ≤ w x) (s : Finset I) (c : I → ℂ) :
    (∫⁻ x in t, ENNReal.ofReal (‖∑ i ∈ s, c i * φ i x‖ ^ 2) ∂ν) ≤
      ENNReal.ofReal (a⁻¹ * ∑ i ∈ s, ‖c i‖ ^ 2) := by
  let u (x : G) := ‖∑ i ∈ s, c i * φ i x‖ ^ 2
  let f (x : G) := ENNReal.ofReal (w x * u x)
  have hu : Continuous u := by unfold u; fun_prop
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (hw.mul hu).measurable
  have hi : ∀ d ∈ Γ, ∀ x, f (d * x) = f x := by
    intro d hd x
    simp only [f, u, hwinv d hd, hinv _ d hd]
  have hh := lintegral_restrict_le_discreteQuotientMeasure Γ hΓ ν t ht hinj univ
    MeasurableSet.univ (fun _ _ => mem_univ _) _ (measurable_out_of_invariant Γ hf hi)
  simp only [Measure.restrict_univ, out_mk_of_invariant Γ f hi] at hh
  have he : (∫⁻ q, f q.out ∂discreteQuotientMeasure Γ hΓ ν) =
      ENNReal.ofReal (∑ i ∈ s, ‖c i‖ ^ 2) := weightedGram_sum (fun q : LeftCosetSpace Γ => hw₀ q.out) h s c
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), ← he]
  refine le_trans ?_ (mul_le_mul_right hh (ENNReal.ofReal a⁻¹))
  rw [← lintegral_const_mul _ hf]
  apply setLIntegral_mono' ht
  intro x hx
  change ENNReal.ofReal (u x) ≤ ENNReal.ofReal a⁻¹ * ENNReal.ofReal (w x * u x)
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
  exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ ha).mpr (mul_le_mul_of_nonneg_right
    (hle x hx) (sq_nonneg _)))

/-- It suffices that around every point there be some nonnegative invariant
weight realizing the same Gram matrix and positive at the point. -/
theorem localBessel_of_weightedGram (hφ : ∀ i, Continuous (φ i))
    (hinv : ∀ i, ∀ d ∈ Γ, ∀ x, φ i (d * x) = φ i x)
    (hw : ∀ x, ∃ w : G → ℝ, Continuous w ∧ (∀ g, 0 ≤ w g) ∧ 0 < w x ∧
      (∀ d ∈ Γ, ∀ g, w (d * g) = w g) ∧
      WeightedGram (discreteQuotientMeasure Γ hΓ ν) (fun i q => φ i q.out) (fun q => w q.out)) :
    LocalBessel ν φ := by
  refine ⟨hφ, fun C hC => ?_⟩
  let p (D : Set G) := ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : Finset I) (c : I → ℂ),
    (∫⁻ x in D, ENNReal.ofReal (‖∑ i ∈ s, c i * φ i x‖ ^ 2) ∂ν) ≤
      ENNReal.ofReal (B * ∑ i ∈ s, ‖c i‖ ^ 2)
  have h : p C := by
    refine hC.induction_on (p := p) ⟨0, le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro D E hDE ⟨B,hB,h⟩
      exact ⟨B,hB,fun s c => (lintegral_mono_set hDE).trans (h s c)⟩
    · rintro D E ⟨B,hB,h⟩ ⟨B',hB',h'⟩
      refine ⟨B+B', add_nonneg hB hB', fun s c => ?_⟩
      rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact (lintegral_union_le _ _ _).trans (add_le_add (h s c) (h' s c))
    · intro x _
      obtain ⟨U,hU,hx,hi⟩ := (isQuotientCoveringMap_mk Γ hΓ).isCoveringMap.isLocalHomeomorph.isLocallyInjective x
      obtain ⟨w,hc,hn,hp,hwinv,hg⟩ := hw x
      obtain ⟨a,ha,hax⟩ := exists_between hp
      let V := U ∩ {z | a < w z}
      have hv : IsOpen V := hU.inter (isOpen_lt continuous_const hc)
      exact ⟨V, mem_nhdsWithin_of_mem_nhds (hv.mem_nhds ⟨hx,hax⟩), a⁻¹, inv_nonneg.mpr ha.le,
        patch_le_of_weightedGram Γ hΓ ν hφ hinv hc hn hwinv hg hv.measurableSet
          (hi.mono inter_subset_left) ha (fun _ hz => le_of_lt hz.2)⟩
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,fun s c => ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
    (by fun_prop)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h s c)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end Quotient
end Langlands.KazhdanPatterson.RankTwoMoments
