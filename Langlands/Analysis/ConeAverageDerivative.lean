import Langlands.Analysis.ConeAverageControl
import Langlands.Analysis.LineDerivWordCalculus
import Langlands.Analysis.CompactLinearParameterIntegralProof

/-! # Differentiation of averages in a cone of regular directions -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff

namespace Langlands.Analysis.ConeAverage

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsFiniteMeasureOnCompacts μ]
    {K U : Set V} {φ f : V → ℂ}

/-- The parameter `t` ranges from zero to one. Squaring introduces a factor of
`t` in the derivative. -/
def avg (K : Set V) (φ f : V → ℂ) (t : ℝ) : ℂ :=
  ∫ y in K, φ y * f ((t ^ 2) • y) ∂μ

theorem hasDerivAt_avg (hK : IsCompact K) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hφ : Continuous φ) {t : ℝ} (ht : ∀ y ∈ K, (t ^ 2) • y ∈ U) :
    HasDerivAt (avg μ K φ f) ((2 * t) •
      ∫ y in K, φ y * fderiv ℝ f ((t ^ 2) • y) y ∂μ) t := by
  let A : V → ℝ →L[ℝ] V := fun y => (ContinuousLinearMap.id ℝ ℝ).smulRight y
  have hA : Continuous A := (ContinuousLinearMap.smulRightL ℝ ℝ V (ContinuousLinearMap.id ℝ ℝ)).continuous
  have hc : Continuous (fun p : V × ℝ => A p.1 p.2 + (0 : V)) :=
    ((hA.comp continuous_fst).clm_apply continuous_snd).add continuous_const
  obtain ⟨W,S,_,hS,hW,hS0,hWS⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := t ^ 2)) (hU.preimage hc) (by
      rintro ⟨y,r⟩ ⟨hy,hr⟩
      change r = t ^ 2 at hr
      subst r
      change t ^ 2 • y + (0 : V) ∈ U
      rw [add_zero]
      exact ht y hy)
  have he : ∀ y ∈ K, ∀ r ∈ S, A y r + (0 : V) ∈ U :=
    fun _ hy _ hr => hWS (a := (_, _)) ⟨hW hy,hr⟩
  have htS : t ^ 2 ∈ S := hS0 (mem_singleton _)
  have H := CompactLinearParameterIntegral.hasFDerivAt_integral (μ := μ)
    hK hS hU hφ hA (continuous_const (y := (0 : V))) hf he htS
  have hI := (CompactLinearParameterIntegral.continuousOn_partialDeriv hU hφ hA
    (continuous_const (y := (0 : V))) hf he).comp
    (continuous_id.prodMk (continuous_const (y := t ^ 2))).continuousOn
    (s := K) (fun y hy => ⟨hy, htS⟩)
  have hD := H.hasDerivAt
  dsimp only [Function.comp_def, id_eq] at hI
  rw [ContinuousLinearMap.integral_apply (hI.integrableOn_compact (μ := μ) hK)] at hD
  have hh := hD.scomp (h := fun r : ℝ => r ^ 2) t ((hasDerivAt_id' t).pow 2)
  unfold avg
  simpa [Function.comp_def, A, smul_eq_mul] using hh

variable [FiniteDimensional ℝ V]

theorem hasDerivAt_avg_word {J : Type*} [Fintype J] (b : Module.Basis J ℝ V)
    (hK : IsCompact K) (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hφ : Continuous φ) (w : List V) {t : ℝ} (ht : ∀ y ∈ K, (t ^ 2) • y ∈ U) :
    HasDerivAt (avg μ K φ (lineDerivWord w f)) ((2 * t) •
      ∑ j, avg μ K (fun y => (b.coord j y : ℂ) * φ y) (lineDerivWord (b j :: w) f) t) t := by
  classical
  have hw := contDiffOn_lineDerivWord hU hf w
  have h := hasDerivAt_avg μ hK hU hw hφ ht
  convert h using 2
  unfold avg
  rw [← integral_finsetSum]
  · apply setIntegral_congr_fun hK.measurableSet
    intro y hy
    have hd := (hw.contDiffAt (hU.mem_nhds (ht y hy))).differentiableAt (by simp)
    have he (j : J) : lineDerivWord (b j :: w) f (t ^ 2 • y) =
        fderiv ℝ (lineDerivWord w f) (t ^ 2 • y) (b j) :=
      lineDerivWord_singleton_of_differentiableAt hd _
    let L := fderiv ℝ (lineDerivWord w f) (t ^ 2 • y)
    have hb := congrArg (fun z => φ y * L z) (b.sum_repr y)
    simp only [map_sum, map_smul, Complex.real_smul, Finset.mul_sum] at hb
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hb
    rw [he]
    change (↑(b.repr y j) * φ y) * L (b j) = _
    ring
  · intro j _
    apply ContinuousOn.integrableOn_compact hK
    exact (((Complex.continuous_ofReal.comp (b.coord j).continuous_of_finiteDimensional).mul hφ).continuousOn).mul
      ((contDiffOn_lineDerivWord hU hf _).continuousOn.comp
        (continuous_const.smul continuous_id).continuousOn ht)

/-- A common power loss in all averaged derivatives gives a bound at the vertex. -/
theorem controlled_vertex {A I : Type*} {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a)
    {F : A → V → ℂ} {Ω : A → Set V} (hK : IsCompact K)
    (ho : ∀ a, IsOpen (Ω a)) (hf : ∀ a, ContDiffOn ℝ ∞ (F a) (Ω a))
    (ht : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, t ^ 2 • y ∈ Ω a)
    (N : ℕ) (hb : ∀ w : List V, ∀ ψ : V → ℂ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ K →
      PowerBound p N (fun a => avg μ K ψ (lineDerivWord w (F a))))
    (hφ : ContDiff ℝ ∞ φ) (hφK : tsupport φ ⊆ K) (hφ1 : ∫ y in K, φ y ∂μ = 1)
    (word : List V) : Controlled p (fun a => ‖lineDerivWord word (F a) 0‖) := by
  let b := Module.finBasis ℝ V
  induction N with
  | zero =>
    have h := (hb word φ hφ hφK).at_zero fun a =>
      (hasDerivAt_avg μ hK (ho a) (contDiffOn_lineDerivWord (ho a) (hf a) word)
        hφ.continuous (ht a 0 (by simp))).continuousAt
    simpa [avg, integral_mul_const, hφ1] using h
  | succ n ih =>
    apply ih
    intro w ψ hψ hψK
    refine (hb w ψ hψ hψK).step hp (fun j a => avg μ K (fun y => (b.coord j y : ℂ) * ψ y)
      (lineDerivWord (b j :: w) (F a))) (fun j => hb _ _ ?_ (tsupport_mul_subset_right.trans hψK)) ?_
    · exact (Complex.ofRealCLM.contDiff.comp (b.coord j).toContinuousLinearMap.contDiff).mul hψ
    · exact fun a t h => hasDerivAt_avg_word μ b hK (ho a) (hf a) hψ.continuous w
        (ht a t (Ioc_subset_Icc_self h))

end Langlands.Analysis.ConeAverage
