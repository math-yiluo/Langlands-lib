import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlat
import Langlands.Analysis.DominatedHolomorphicIntegral

/-! # Holomorphy in a region of absolute convergence for smooth Jacquet integrals -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory Metric Filter
open scoped _root_.Topology

section Scalar

variable {X : Type*} {F : ℂ → X → ℂ}

/-- The slope can vary with the integration variable and need not be real. -/
def ExponentialSlices (F : ℂ → X → ℂ) : Prop :=
  ∀ x, ∃ a b : ℂ, ∀ z, F z x = Complex.exp (z * a) * b

namespace ExponentialSlices

theorem differentiable (h : ExponentialSlices F) (x : X) :
    Differentiable ℂ (fun z => F z x) := by
  obtain ⟨a, b, hx⟩ := h x
  simp_rw [hx]
  fun_prop

private theorem corner {z t : ℂ} {r : ℝ} (ht : t ∈ ball z r) (a : ℂ) :
    ∃ u v : ℝ, (u = r ∨ u = -r) ∧ (v = r ∨ v = -r) ∧
      (t * a).re ≤ ((z + (⟨u, v⟩ : ℂ)) * a).re := by
  rw [mem_ball, dist_eq_norm] at ht
  have hr := abs_le.mp ((Complex.abs_re_le_norm (t - z)).trans ht.le)
  have hi := abs_le.mp ((Complex.abs_im_le_norm (t - z)).trans ht.le)
  simp only [Complex.sub_re, Complex.sub_im] at hr hi
  obtain ⟨u, hu, h₁⟩ : ∃ u : ℝ, (u = r ∨ u = -r) ∧ (t.re - z.re) * a.re ≤ u * a.re := by
    rcases le_total 0 a.re with ha | ha
    · exact ⟨r, .inl rfl, mul_le_mul_of_nonneg_right hr.2 ha⟩
    · exact ⟨-r, .inr rfl, mul_le_mul_of_nonpos_right hr.1 ha⟩
  obtain ⟨v, hv, h₂⟩ : ∃ v : ℝ, (v = r ∨ v = -r) ∧ v * a.im ≤ (t.im - z.im) * a.im := by
    rcases le_total 0 a.im with ha | ha
    · exact ⟨-r, .inr rfl, mul_le_mul_of_nonneg_right hi.1 ha⟩
    · exact ⟨r, .inl rfl, mul_le_mul_of_nonpos_right hi.2 ha⟩
  refine ⟨u, v, hu, hv, ?_⟩
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im]
  linarith

variable [MeasurableSpace X] {μ : Measure X} {A : Set ℂ}

/-- Four values of the integrand dominate its norm on a disk. -/
theorem majorant (h : ExponentialSlices F) (ho : IsOpen A)
    (hi : ∀ z ∈ A, Integrable (F z) μ) (z : ℂ) (hz : z ∈ A) :
    ∃ r : ℝ, 0 < r ∧ ball z (2 * r) ⊆ A ∧ ∃ g : X → ℝ, Integrable g μ ∧
      ∀ x, ∀ t ∈ ball z (2 * r), ‖F t x‖ ≤ g x := by
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp ho z hz
  let r := ε / 8
  let d := 2 * r
  let K := fun u v : ℝ => F (z + (⟨u, v⟩ : ℂ))
  have hK (u v : ℝ) (hu : |u| = d) (hv : |v| = d) : Integrable (K u v) μ := by
    apply hi _ (hsub ?_)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    change |u| + |v| < ε
    rw [hu, hv]
    dsimp [d, r]
    linarith
  have hd : |d| = d := abs_of_pos (by dsimp [d, r]; positivity)
  have hn : |-d| = d := (abs_neg d).trans hd
  refine ⟨r, by dsimp [r]; positivity, (ball_subset_ball (by dsimp [r]; linarith)).trans hsub,
    fun x => (‖K d d x‖ + ‖K d (-d) x‖) + (‖K (-d) d x‖ + ‖K (-d) (-d) x‖),
    ((hK _ _ hd hd).norm.add (hK _ _ hd hn).norm).add
      ((hK _ _ hn hd).norm.add (hK _ _ hn hn).norm), ?_⟩
  intro x t ht
  obtain ⟨a, b, hx⟩ := h x
  obtain ⟨u, v, hu, hv, hc⟩ := corner ht a
  have hk : ‖F t x‖ ≤ ‖K u v x‖ := by
    dsimp only [K]
    rw [hx, hx, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hc) (norm_nonneg _)
  apply hk.trans
  change u = d ∨ u = -d at hu
  change v = d ∨ v = -d at hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    linarith [norm_nonneg (K d d x), norm_nonneg (K d (-d) x),
      norm_nonneg (K (-d) d x), norm_nonneg (K (-d) (-d) x)]

theorem analytic_integral (h : ExponentialSlices F) (ho : IsOpen A)
    (hi : ∀ z ∈ A, Integrable (F z) μ) : AnalyticOnNhd ℂ (fun z => ∫ x, F z x ∂μ) A := by
  classical
  let K := A.indicator F
  have hK : ∀ z ∈ A, K z = F z := fun z hz => Set.indicator_of_mem hz F
  have hmeas (z : ℂ) : AEStronglyMeasurable (K z) μ := by
    by_cases hz : z ∈ A
    · rw [hK z hz]
      exact (hi z hz).aestronglyMeasurable
    · rw [show K z = 0 from Set.indicator_of_notMem hz F]
      exact aestronglyMeasurable_const
  have hdiff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (fun z => K z x) A := by
    filter_upwards with x
    exact (h.differentiable x).differentiableOn.congr fun z hz => by rw [hK z hz]
  apply DifferentiableOn.analyticOnNhd _ ho
  apply DifferentiableOn.congr (f := fun z => ∫ x, K z x ∂μ) _ (fun z hz => by rw [hK z hz])
  apply (Langlands.Analysis.dominatedHolomorphicIntegral μ A K hmeas hdiff ?_).2
  intro z hz
  obtain ⟨r, hr, hb, g, hg, hbound⟩ := h.majorant ho hi z hz
  refine ⟨r, hr, hb, g, hg, ?_⟩
  filter_upwards with x t ht
  rw [hK t (hb ht)]
  exact hbound x t ht

end ExponentialSlices
end Scalar

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}
  {U : Subgroup G} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {ν δ : P.ComplexDual} {f : ∀ z : ℂ, P.normalizedInductionSmooth σ (ν + z • δ)}

theorem Flat.exponential_integrand (hf : Flat σ (fun z => ν + z • δ) f)
    (c : JacquetCell U) (χ : U →* ℂˣ) (ω : Module.Dual ℂ σ.Space) :
    ExponentialSlices (fun z => integrand c χ ω (f z)) := by
  intro n
  let g := n.val⁻¹ * c.long
  refine ⟨-δ (P.iwasawaHeight g), integrand c χ ω (f 0) n, ?_⟩
  intro z
  change integrand c χ ω (f z) n = _
  rw [hf.eq_flatTransport 0 z]
  simp only [integrand, flatTransport_apply, map_smul, smul_eq_mul, mul_assoc]
  have e : ((ν + (0 : ℂ) • δ) - (ν + z • δ)) (P.iwasawaHeight g) =
      z * -δ (P.iwasawaHeight g) := by
    let H := P.iwasawaHeight g
    change (ν H + 0 * δ H) - (ν H + z * δ H) = z * -δ H
    ring
  simp only [g] at e ⊢
  rw [e]

theorem Flat.analytic_jacquet (hf : Flat σ (fun z => ν + z • δ) f)
    {c : JacquetCell U} {χ : U →* ℂˣ} {ω : Module.Dual ℂ σ.Space} {A : Set ℂ}
    (ho : IsOpen A) (hi : ∀ z ∈ A, Integrable (integrand c χ ω (f z)) c.μ) :
    AnalyticOnNhd ℂ (fun z => ∫ n, integrand c χ ω (f z) n ∂c.μ) A :=
  (hf.exponential_integrand c χ ω).analytic_integral ho hi

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
