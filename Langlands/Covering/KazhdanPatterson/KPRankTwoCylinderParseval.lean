import Langlands.Covering.KazhdanPatterson.KPRankTwoCompactParseval
import Langlands.Analysis.CoordinatePlancherel
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open MeasureTheory Filter Set
open scoped ComplexConjugate ComplexInnerProductSpace FourierTransform
namespace Langlands.KazhdanPatterson.RankTwoMoments

private theorem real_parseval {f g : ℝ → ℂ} (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g) :
    Integrable (fun s => 𝓕 f s * conj (𝓕 g s)) ∧
    (∫ s, 𝓕 f s * conj (𝓕 g s)) = ∫ t, f t * conj (g t) := by
  have hf₂ : MemLp f 2 := hf.memLp_of_hasCompactSupport hf'
  have hg₂ : MemLp g 2 := hg.memLp_of_hasCompactSupport hg'
  have hf₃ := Langlands.Analysis.ae_fourier_toLp_eq (hf.integrable_of_hasCompactSupport hf') hf₂
  have hg₃ := Langlands.Analysis.ae_fourier_toLp_eq (hg.integrable_of_hasCompactSupport hg') hg₂
  have he : (fun s => inner ℂ (𝓕 (hg₂.toLp g) s) (𝓕 (hf₂.toLp f) s)) =ᵐ[volume]
      fun s => 𝓕 f s * conj (𝓕 g s) := by
    filter_upwards [hf₃,hg₃] with s hs ht
    rw [hs,ht,RCLike.inner_apply]
  refine ⟨(L2.integrable_inner _ _).congr he, ?_⟩
  rw [← integral_congr_ae he,← L2.inner_def,Lp.inner_fourier_eq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf₂.coeFn_toLp,hg₂.coeFn_toLp] with s hs ht
  rw [hs,ht,RCLike.inner_apply]

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
local notation "D" => PontryaginDual G
local notation "X" => ℝ × G

/-- The compact Fourier coefficients as functions of the real height. -/
def splitHeightCoeff (f : X → ℂ) (χ : D) (t : ℝ) : ℂ :=
  splitCompactCoeff μ (fun x => f (t,x)) χ

/-- The Fourier transform relative to real height and compact Haar probability. -/
def splitCylinderFourier (f : X → ℂ) (χ : D) : ℝ → ℂ := 𝓕 (splitHeightCoeff μ f χ)

variable {f g : ℝ × G → ℂ} (hf : Continuous f) (hf' : HasCompactSupport f)
    (hg : Continuous g) (hg' : HasCompactSupport g)
include hf hf'

omit [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G] [IsProbabilityMeasure μ] in
theorem splitHeightCoeff_regular (χ : D) :
    Continuous (splitHeightCoeff μ f χ) ∧ HasCompactSupport (splitHeightCoeff μ f χ) := by
  constructor
  · have hc : Continuous (fun p : X => f p * conj (χ p.2 : ℂ)) :=
      hf.mul (Complex.continuous_conj.comp (continuous_subtype_val.comp
        (χ.continuous.comp continuous_snd)))
    have h := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun t x => f (t,x) * conj (χ x : ℂ)) hc isCompact_univ
    rw [Measure.restrict_univ] at h
    exact h
  · apply HasCompactSupport.of_support_subset_isCompact (hf'.image continuous_fst)
    intro t ht
    by_contra hn
    have he (x : G) : f (t,x) = 0 := by
      by_contra h
      exact hn ⟨(t,x),subset_tsupport _ h,rfl⟩
    exact ht (by simp [splitHeightCoeff,splitCompactCoeff,he])

private theorem coeff_diagonal :
    HasSum (fun χ : D => ∫ t, ‖splitHeightCoeff μ f χ t‖ ^ 2)
      (∫ t, ∫ x, ‖f (t,x)‖ ^ 2 ∂μ) := by
  have := countable_compactDual G
  have h (t : ℝ) := hasSum_sq_splitCompactCoeff μ
    (f := fun x => f (t,x)) (hf.comp (continuous_const.prodMk continuous_id))
  refine hasSum_integral_of_dominated_convergence (fun χ t => ‖splitHeightCoeff μ f χ t‖ ^ 2)
    (fun χ => ((splitHeightCoeff_regular μ hf hf' χ).1.norm.pow 2).aestronglyMeasurable)
    (fun χ => Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun t => (h t).summable) ?_ (Eventually.of_forall h)
  · exact le_of_eq (Real.norm_of_nonneg (sq_nonneg _))
  · have hi : Integrable (fun p => ‖f p‖ ^ 2) (volume.prod μ) :=
      (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp (hf.memLp_of_hasCompactSupport hf')
    exact hi.integral_prod_left.congr (Eventually.of_forall fun t => (h t).tsum_eq.symm)

private theorem coeff_diagonal_fourier :
    HasSum (fun χ : D => ∫ s, ‖splitCylinderFourier μ f χ s‖ ^ 2)
      (∫ t, ∫ x, ‖f (t,x)‖ ^ 2 ∂μ) := by
  refine (coeff_diagonal μ hf hf').congr_fun fun χ => ?_
  obtain ⟨h,k⟩ := splitHeightCoeff_regular μ hf hf' χ
  have he := (real_parseval h k h k).2
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,integral_complex_ofReal,
    Complex.ofReal_inj] at he
  exact he

omit hf hf' in
private theorem amplitude_bound (z w : ℂ) : ‖z * conj w‖ ≤ ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_mul,RCLike.norm_conj]
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

include hg hg'

omit [T2Space G] [IsTopologicalGroup G] [SecondCountableTopology G] [IsProbabilityMeasure μ] in
theorem splitCylinderFourier_integrable (χ : D) :
    Integrable (fun s => splitCylinderFourier μ f χ s * conj (splitCylinderFourier μ g χ s)) := by
  obtain ⟨a,b⟩ := splitHeightCoeff_regular μ hf hf' χ
  obtain ⟨c,d⟩ := splitHeightCoeff_regular μ hg hg' χ
  exact (real_parseval a b c d).1

theorem summable_splitCylinderFourier :
    Summable fun χ : D => ∫ s, ‖splitCylinderFourier μ f χ s * conj (splitCylinderFourier μ g χ s)‖ := by
  have hi {u : X → ℂ} (hu : Continuous u) (hu' : HasCompactSupport u) (χ : D) :
      Integrable fun s => ‖splitCylinderFourier μ u χ s‖ ^ 2 := by
    have h := (splitCylinderFourier_integrable μ hu hu' hu hu' χ).norm
    simpa only [norm_mul,RCLike.norm_conj,sq] using h
  refine ((coeff_diagonal_fourier μ hf hf').summable.add
    (coeff_diagonal_fourier μ hg hg').summable).of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun χ => ?_)
  rw [← integral_add (hi hf hf' χ) (hi hg hg' χ)]
  exact integral_mono (splitCylinderFourier_integrable μ hf hf' hg hg' χ).norm
    ((hi hf hf' χ).add (hi hg hg' χ)) fun _ => amplitude_bound _ _

/-- Parseval with one real parameter for every compact character. -/
theorem hasSum_splitCylinderFourier :
    HasSum (fun χ : D => ∫ s, splitCylinderFourier μ f χ s * conj (splitCylinderFourier μ g χ s))
      (∫ t, ∫ x, f (t,x) * conj (g (t,x)) ∂μ) := by
  have := countable_compactDual G
  have h (t : ℝ) := hasSum_splitCompactCoeff μ
    (f := fun x => f (t,x)) (g := fun x => g (t,x))
    (hf.comp (continuous_const.prodMk continuous_id)) (hg.comp (continuous_const.prodMk continuous_id))
  have hs {u : X → ℂ} (hu : Continuous u) (t : ℝ) := hasSum_sq_splitCompactCoeff μ
    (f := fun x => u (t,x)) (hu.comp (continuous_const.prodMk continuous_id))
  have hi {u : X → ℂ} (hu : Continuous u) (hu' : HasCompactSupport u) :
      Integrable (fun p => ‖u p‖ ^ 2) (volume.prod μ) :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp (hu.memLp_of_hasCompactSupport hu')
  refine (hasSum_integral_of_dominated_convergence
    (F := fun χ t => splitHeightCoeff μ f χ t * conj (splitHeightCoeff μ g χ t))
    (fun χ t => ‖splitHeightCoeff μ f χ t‖ ^ 2 + ‖splitHeightCoeff μ g χ t‖ ^ 2)
    (fun χ => ((splitHeightCoeff_regular μ hf hf' χ).1.mul
      (Complex.continuous_conj.comp (splitHeightCoeff_regular μ hg hg' χ).1)).aestronglyMeasurable)
    (fun _ => Eventually.of_forall fun _ => amplitude_bound _ _)
    (Eventually.of_forall fun t => ((hs hf t).add (hs hg t)).summable) ?_
    (Eventually.of_forall h)).congr_fun fun χ => ?_
  · exact ((hi hf hf').integral_prod_left.add (hi hg hg').integral_prod_left).congr
      (Eventually.of_forall fun t => ((hs hf t).add (hs hg t)).tsum_eq.symm)
  · obtain ⟨a,b⟩ := splitHeightCoeff_regular μ hf hf' χ
    obtain ⟨c,d⟩ := splitHeightCoeff_regular μ hg hg' χ
    exact (real_parseval a b c d).2

end Langlands.KazhdanPatterson.RankTwoMoments
