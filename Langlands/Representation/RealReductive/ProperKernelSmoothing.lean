import Langlands.Representation.RealReductive.InductionSmoothing

/-!
# Smoothing integrals over a proper map into the group

A variant of the smoothing integrals of `InductionSmoothing` in which the integration runs
over a space `Z` mapped into the group `G` by a continuous map `j` with compact preimages of
compact sets, such as the inclusion of a closed subgroup.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Topology Filter Set
open scoped ContDiff

namespace Langlands.RealReductive

section ProperKernel

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Z : Type*} [TopologicalSpace Z]
  {ι : G → A} {Θ : A × A → ℝ} {j : Z → G}

/-- For continuous multiplicative `ι`, a continuous map `j : Z → G` with compact preimages of
compact sets, continuous `f` and `g` in a compact set `Γ`, the integrands
`z ↦ Θ (ι g, ι (j z)) f(z)` are dominated by a constant times the indicator of one compact
set. -/
theorem IsSmoothingKernel.exists_bound_proper (hι : ∀ g h, ι (g * h) = ι g * ι h)
    (hιc : Continuous ι) (hΘ : IsSmoothingKernel ι Θ) (hjc : Continuous j)
    (hj : ∀ K : Set G, IsCompact K → IsCompact (j ⁻¹' K)) {f : Z → E} (hf : Continuous f)
    {Γ : Set G} (hΓ : IsCompact Γ) :
    ∃ Y : Set Z, IsCompact Y ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ g ∈ Γ, ∀ z, ‖Θ (ι g, ι (j z)) • f z‖ ≤ Y.indicator (fun _ => C) z := by
  obtain ⟨hc, S, hS, hT, hsupp⟩ := hΘ
  set K := (fun p : G × G => p.1⁻¹ * p.2) '' (Γ ×ˢ (ι ⁻¹' S)) with hKdef
  have hK : IsCompact K :=
    (hΓ.prod hT).image (continuous_fst.inv.mul continuous_snd)
  have hY : IsCompact (j ⁻¹' K) := hj K hK
  have hcont : Continuous fun p : G × Z => ‖Θ (ι p.1, ι (j p.2)) • f p.2‖ :=
    ((hc.continuous.comp ((hιc.comp continuous_fst).prodMk
      (hιc.comp (hjc.comp continuous_snd)))).smul (hf.comp continuous_snd)).norm
  obtain ⟨C, hC⟩ := (hΓ.prod hY).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨j ⁻¹' K, hY, max C 0, le_max_right _ _, fun g hg z => ?_⟩
  by_cases h : Θ (ι g, ι (j z)) = 0
  · rw [h, zero_smul, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) _
  · have hgz : g * j z ∈ ι ⁻¹' S := by
      show ι (g * j z) ∈ S
      rw [hι]
      exact hsupp _ h
    have hz : z ∈ j ⁻¹' K := ⟨(g, g * j z), ⟨hg, hgz⟩, by simp⟩
    rw [Set.indicator_of_mem hz]
    have := hC (g, z) ⟨hg, hz⟩
    rw [norm_norm] at this
    exact this.trans (le_max_left _ _)

omit [Group G] [IsTopologicalGroup G] in
/-- For continuous `ι`, `j` and `f` and fixed `a`, the integrand `z ↦ Θ (a, ι (j z)) f(z)` is
continuous. -/
theorem IsSmoothingKernel.continuous_apply_proper (hιc : Continuous ι)
    (hΘ : IsSmoothingKernel ι Θ) (hjc : Continuous j) {f : Z → E} (hf : Continuous f) (a : A) :
    Continuous fun z => Θ (a, ι (j z)) • f z :=
  (hΘ.1.continuous.comp (continuous_const.prodMk (hιc.comp hjc))).smul hf

variable [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] [T2Space Z]
  (μ : Measure Z) [IsFiniteMeasureOnCompacts μ]

/-- For continuous multiplicative `ι` and continuous `f`, the integrand of the smoothing
integral over a proper map is integrable. -/
theorem IsSmoothingKernel.integrable_proper (hι : ∀ g h, ι (g * h) = ι g * ι h)
    (hιc : Continuous ι) (hΘ : IsSmoothingKernel ι Θ) (hjc : Continuous j)
    (hj : ∀ K : Set G, IsCompact K → IsCompact (j ⁻¹' K)) {f : Z → E} (hf : Continuous f)
    (g : G) : Integrable (fun z => Θ (ι g, ι (j z)) • f z) μ := by
  obtain ⟨Y, hY, C, -, hC⟩ :=
    hΘ.exists_bound_proper hι hιc hjc hj hf (isCompact_singleton (x := g))
  exact (integrable_indicator_const_of_isCompact μ hY C).mono'
    (hΘ.continuous_apply_proper hιc hjc hf _).aestronglyMeasurable
    (Eventually.of_forall fun z => hC g rfl z)

/-- **The smoothing integral over a proper map** `g ↦ ∫ Θ (ι g, ι (j z)) f(z) dμ(z)`,
Mathlib's (total) Bochner integral. -/
def properKernelIntegral (ι : G → A) (Θ : A × A → ℝ) (j : Z → G) (f : Z → E) (g : G) : E :=
  ∫ z, Θ (ι g, ι (j z)) • f z ∂μ

/-- The smoothing integral over a proper map of a continuous function is continuous on a
locally compact group. -/
theorem continuous_properKernelIntegral [LocallyCompactSpace G] [FirstCountableTopology G]
    (hι : ∀ g h, ι (g * h) = ι g * ι h) (hιc : Continuous ι) (hΘ : IsSmoothingKernel ι Θ)
    (hjc : Continuous j) (hj : ∀ K : Set G, IsCompact K → IsCompact (j ⁻¹' K)) {f : Z → E}
    (hf : Continuous f) : Continuous (properKernelIntegral μ ι Θ j f) := by
  refine continuous_iff_continuousAt.mpr fun g₀ => ?_
  obtain ⟨V, hVc, hV⟩ := exists_compact_mem_nhds g₀
  obtain ⟨Y, hY, C, -, hC⟩ := hΘ.exists_bound_proper hι hιc hjc hj hf hVc
  have hcont : Continuous fun p : G × Z => Θ (ι p.1, ι (j p.2)) • f p.2 :=
    (hΘ.1.continuous.comp ((hιc.comp continuous_fst).prodMk
      (hιc.comp (hjc.comp continuous_snd)))).smul (hf.comp continuous_snd)
  show ContinuousAt (fun g => ∫ z, Θ (ι g, ι (j z)) • f z ∂μ) g₀
  refine continuousAt_of_dominated (bound := Y.indicator fun _ => C) ?_ ?_
    (integrable_indicator_const_of_isCompact μ hY C) ?_
  · exact Eventually.of_forall fun g =>
      (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [hV] with g hg
    exact Eventually.of_forall fun z => hC g hg z
  · exact Eventually.of_forall fun z =>
      (hcont.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Differentiation under the integral sign for the smoothing integral over a proper map:
along a one-parameter subgroup `γ` with `ι (γ t) = exp (t x)`, the derivative at `0` of
`t ↦ (properKernelIntegral Θ f) (g γ(t))` is the smoothing integral against the kernel
derivative `kernelDerivative x Θ`. -/
theorem hasDerivAt_properKernelIntegral [CompleteSpace A] (hι : ∀ g h, ι (g * h) = ι g * ι h)
    (hιc : Continuous ι) (hΘ : IsSmoothingKernel ι Θ) (hjc : Continuous j)
    (hj : ∀ K : Set G, IsCompact K → IsCompact (j ⁻¹' K)) {f : Z → E} (hf : Continuous f)
    (γ : Multiplicative ℝ →* G) (x : A) (hγ : Continuous fun t : ℝ => γ (Multiplicative.ofAdd t))
    (hγx : ∀ t : ℝ, ι (γ (Multiplicative.ofAdd t)) = NormedSpace.exp (t • x)) (g : G) :
    HasDerivAt (fun t : ℝ => properKernelIntegral μ ι Θ j f (g * γ (Multiplicative.ofAdd t)))
      (properKernelIntegral μ ι (kernelDerivative x Θ) j f g) 0 := by
  have hΘ' := hΘ.derivative x
  set Γ := (fun t : ℝ => g * γ (Multiplicative.ofAdd t)) '' Icc (-1) 1 with hΓdef
  have hΓ : IsCompact Γ := isCompact_Icc.image (continuous_const.mul hγ)
  obtain ⟨Y, hY, C, -, hC⟩ := hΘ'.exists_bound_proper hι hιc hjc hj hf hΓ
  have he : ∀ s : ℝ, ι (g * γ (Multiplicative.ofAdd s)) = ι g * NormedSpace.exp (s • x) :=
    fun s => by rw [hι, hγx]
  have hd : Differentiable ℝ Θ := hΘ.1.differentiable (by simp)
  have hdiff : ∀ (z : Z) (t : ℝ), HasDerivAt
      (fun s : ℝ => Θ (ι (g * γ (Multiplicative.ofAdd s)), ι (j z)) • f z)
      (kernelDerivative x Θ (ι (g * γ (Multiplicative.ofAdd t)), ι (j z)) • f z) t := by
    intro z t
    have h1 : HasDerivAt (fun s : ℝ => ι g * NormedSpace.exp (s • x))
        (ι g * (NormedSpace.exp (t • x) * x)) t :=
      (hasDerivAt_exp_smul_const x t).const_mul (ι g)
    have h2 := ((hd (ι g * NormedSpace.exp (t • x), ι (j z))).hasFDerivAt.comp_hasDerivAt t
      (h1.prodMk (hasDerivAt_const t (ι (j z))))).smul_const (f z)
    have e : kernelDerivative x Θ (ι g * NormedSpace.exp (t • x), ι (j z)) =
        fderiv ℝ Θ (ι g * NormedSpace.exp (t • x), ι (j z))
          (ι g * (NormedSpace.exp (t • x) * x), 0) := by
      simp only [kernelDerivative, mul_assoc]
    simp only [he]
    rw [e]
    exact h2
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (F := fun (t : ℝ) (z : Z) => Θ (ι (g * γ (Multiplicative.ofAdd t)), ι (j z)) • f z)
    (F' := fun (t : ℝ) (z : Z) =>
      kernelDerivative x Θ (ι (g * γ (Multiplicative.ofAdd t)), ι (j z)) • f z)
    (bound := Y.indicator fun _ => C) (Icc_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun t =>
      (hΘ.continuous_apply_proper hιc hjc hf _).aestronglyMeasurable)
    (hΘ.integrable_proper μ hι hιc hjc hj hf _)
    ((hΘ'.continuous_apply_proper hιc hjc hf _).aestronglyMeasurable)
    (Eventually.of_forall fun z t ht => hC _ ⟨t, ht, rfl⟩ z)
    (integrable_indicator_const_of_isCompact μ hY C)
    (Eventually.of_forall fun z t _ => hdiff z t)
  have h0 : g * γ (Multiplicative.ofAdd (0 : ℝ)) = g := by simp
  simpa only [properKernelIntegral, h0] using key.2

/-- **Smoothing integrals over a proper map are smooth along one-parameter subgroups** whose
image under `ι` is `t ↦ exp (t x)`, for continuous multiplicative `ι` on a locally compact
group and a complete algebra `A`. -/
theorem isSmoothAlong_properKernelIntegral [CompleteSpace A] [LocallyCompactSpace G]
    [FirstCountableTopology G]
    (hι : ∀ g h, ι (g * h) = ι g * ι h) (hιc : Continuous ι) (hΘ : IsSmoothingKernel ι Θ)
    (hjc : Continuous j) (hj : ∀ K : Set G, IsCompact K → IsCompact (j ⁻¹' K))
    {f : Z → E} (hf : Continuous f) {ι' : Type*} (γ : ι' → Multiplicative ℝ →* G)
    (x : ι' → A) (hγ : ∀ i, Continuous fun t : ℝ => γ i (Multiplicative.ofAdd t))
    (hγx : ∀ i (t : ℝ), ι (γ i (Multiplicative.ofAdd t)) = NormedSpace.exp (t • x i)) :
    IsSmoothAlong γ (properKernelIntegral μ ι Θ j f) :=
  ⟨fun w => properKernelIntegral μ ι (kernelWord x w Θ) j f, rfl,
    fun w => continuous_properKernelIntegral μ hι hιc (hΘ.word x w) hjc hj hf,
    fun i w h => hasDerivAt_properKernelIntegral μ hι hιc (hΘ.word x w) hjc hj hf (γ i) (x i)
      (hγ i) (hγx i) h⟩

end ProperKernel

end Langlands.RealReductive
