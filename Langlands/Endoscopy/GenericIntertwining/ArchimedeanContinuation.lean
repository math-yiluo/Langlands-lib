import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.LocallyConvex.Barrelled

/-! # Continuity of a weakly holomorphic continuation on a barrelled space -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Filter Set Metric
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E]
    [ContinuousSMul ℂ E] [BarrelledSpace ℂ E]
    {F : ℂ → Module.Dual ℂ E} {A D : Set ℂ}

/-- Continuity in the vector variable on the indicated parameter set. -/
def ContinuousForms (F : ℂ → Module.Dual ℂ E) (A : Set ℂ) : Prop :=
  ∀ z ∈ A, Continuous (F z)

namespace ContinuousForms

private theorem analytic_iter (f : ℂ → ℂ) {z : ℂ} (hf : AnalyticAt ℂ f z) (n : ℕ) :
    AnalyticAt ℂ (iteratedDeriv n f) z := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- Derivatives at interior points are pointwise limits of continuous linear forms. -/
theorem jet (h : ContinuousForms F A) (ho : IsOpen A)
    (ha : ∀ v, AnalyticOnNhd ℂ (fun z => F z v) A) (n : ℕ) :
    ∀ z ∈ A, ∃ L : E →L[ℂ] ℂ, ∀ v, L v = iteratedDeriv n (fun t => F t v) z := by
  classical
  induction n with
  | zero =>
    intro z hz
    exact ⟨⟨F z, h z hz⟩, fun v => by simp⟩
  | succ n ih =>
    choose! L hL using ih
    intro z hz
    let g := fun t : ℂ => (t - z)⁻¹ • (L t - L z)
    have ht : Tendsto (fun t v => g t v) (𝓝[≠] z)
        (𝓝 (fun v => iteratedDeriv (n+1) (fun t => F t v) z)) := by
      apply tendsto_pi_nhds.mpr
      intro v
      rw [iteratedDeriv_succ]
      apply (hasDerivAt_iff_tendsto_slope.mp
        (analytic_iter _ (ha v z hz) n).differentiableAt.hasDerivAt).congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hz)] with t ht
      simp only [g, slope_def_module, smul_apply, sub_apply, hL t ht, hL z hz]
    exact ⟨continuousLinearMapOfTendsto g ht, fun _ => rfl⟩

/-- Taylor expansion extends continuity to each disk of holomorphy centred
in the initial open region. -/
theorem disk (h : ContinuousForms F A) (ho : IsOpen A) (hs : A ⊆ D)
    (ha : ∀ v, AnalyticOnNhd ℂ (fun z => F z v) D) {z : ℂ} (hz : z ∈ A)
    {r : ℝ} (hr : ball z r ⊆ D) : ContinuousForms F (ball z r) := by
  intro w hw
  choose L hL using fun n => h.jet ho (fun v => (ha v).mono hs) n z hz
  let p (m : ℕ) := ∑ n ∈ Finset.range m, (n.factorial : ℂ)⁻¹ • (w - z) ^ n • L n
  have ht : Tendsto (fun m v => p m v) atTop (𝓝 (fun v => F w v)) := by
    apply tendsto_pi_nhds.mpr
    intro v
    have hf : DifferentiableOn ℂ (fun t => F t v) (ball z r) :=
      fun t h => (ha v t (hr h)).differentiableAt.differentiableWithinAt
    simpa only [p, sum_apply, smul_apply, hL] using
      (Complex.hasSum_taylorSeries_on_ball hf hw).tendsto_sum_nat
  exact (continuousLinearMapOfTendsto p ht).continuous

/-- Propagation from any nonempty open set of continuous evaluations. -/
theorem propagate (h : ContinuousForms F A) (ho : IsOpen A) (hne : A.Nonempty)
    (hs : A ⊆ D) (hd : IsOpen D) (hc : IsPreconnected D)
    (ha : ∀ v, AnalyticOnNhd ℂ (fun z => F z v) D) : ContinuousForms F D := by
  let U := interior {z | Continuous (F z)} ∩ D
  have hu : IsOpen U := isOpen_interior.inter hd
  have hin : A ⊆ U := subset_inter (interior_maximal h ho) hs
  have init : (D ∩ U).Nonempty := hne.mono (subset_inter hs hin)
  have good : ContinuousForms F U := fun z hz =>
    (show z ∈ {t | Continuous (F t)} from interior_subset hz.1)
  suffices H : closure U ∩ D ⊆ U from fun z hz =>
    good z (hc.subset_of_closure_inter_subset hu init H hz)
  rintro z ⟨hz, hD⟩
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hd z hD
  obtain ⟨y,hy,hzy⟩ := Metric.mem_closure_iff.mp hz (r / 2) (half_pos hr)
  have hyD : ball y (r / 2) ⊆ D := by
    intro w hw
    apply hball
    rw [mem_ball] at hw ⊢
    linarith [dist_triangle w y z, dist_comm y z]
  have hb := good.disk hu inter_subset_right ha hy hyD
  exact ⟨interior_maximal hb isOpen_ball (mem_ball.mpr hzy), hD⟩

end ContinuousForms
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
