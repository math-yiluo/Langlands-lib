import Langlands.Covering.KazhdanPatterson.KPEisensteinUniformHolomorphyStatement
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerContinuationStatement
import Langlands.Covering.KazhdanPatterson.BorelWhittakerComparison
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUnfoldingProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLimit
import Langlands.Covering.KazhdanPatterson.KPExceptionalNormalizingLimit
import Langlands.Covering.UnitriangularPatternDomain
import Langlands.Analysis.SeveralComplex.ParametricIntegral
import Langlands.Analysis.SeveralComplex.ParametricHolomorphy

/-!
# The Whittaker coefficients of the Kazhdan–Patterson Eisenstein series from uniform bounds

`kpEisensteinWhittakerContinuationProperties_of_uniform` derives the continuation and the residue
of the Whittaker coefficients of the Eisenstein series (`KPEisensteinWhittakerContinuationProperties`,
Theorem II.2.3 of Kazhdan and Patterson, parts 1 and 3) from the uniform analytic properties of the
continued series (`KPEisensteinUniformHolomorphyProperties`) and the limit of the normalizing
product at the exceptional points. The Whittaker coefficient is an integral over a fundamental
domain of `N(K)` in `N(𝔸_K)` contained in a compact set (`borelWhittakerDomainIntegral`), and
holomorphy and limits pass through it under bounds uniform on compact sets.
`kpEisensteinWhittakerContinuationStatement_of_uniform` is the resulting implication
`KPEisensteinUniformHolomorphyStatement → KPEisensteinWhittakerContinuationStatement` for the cover
of Kazhdan and Patterson.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set Metric _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open Langlands.Analysis.SeveralComplex
open KTheory GlobalClassFieldTheory.Reciprocity
open scoped Manifold NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u v w

section Analysis

variable {r : ℕ}

/-- The points at which every `Λ i j`, `i < j`, is analytic at `b + n(ν i - ν j)` form an open
set. -/
theorem isOpen_setOf_forall_analyticAt_affine (n : ℕ) (b : ℂ) (Λ : Fin r → Fin r → ℂ → ℂ) :
    IsOpen {ν : Fin r → ℂ | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (b + n * (ν i - ν j))} := by
  have hset : {ν : Fin r → ℂ | ∀ i j : Fin r, i < j →
      AnalyticAt ℂ (Λ i j) (b + n * (ν i - ν j))} =
      ⋂ i : Fin r, ⋂ j : Fin r, {ν | i < j → AnalyticAt ℂ (Λ i j) (b + n * (ν i - ν j))} := by
    ext ν
    simp
  rw [hset]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  by_cases hij : i < j
  · simp only [hij, true_implies]
    have hc : Continuous fun ν : Fin r → ℂ => b + (n : ℂ) * (ν i - ν j) := by fun_prop
    exact (isOpen_analyticAt ℂ (Λ i j)).preimage hc
  · simp only [hij, false_implies, ofPred_true]
    exact isOpen_univ

/-- If every `Λ i j`, `i < j`, is meromorphic on `ℂ`, the points at which every `Λ i j` is
analytic at `b + n(ν i - ν j)` form a dense set. -/
theorem dense_setOf_forall_analyticAt_affine (n : ℕ) [NeZero n] (b : ℂ)
    {Λ : Fin r → Fin r → ℂ → ℂ} (hΛ : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ) :
    Dense {ν : Fin r → ℂ | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (b + n * (ν i - ν j))} := by
  intro ν₀
  rw [mem_closure_iff_nhds]
  intro t ht
  let v : Fin r → ℂ := fun i => (i.val : ℂ)
  have hpair : ∀ i j : Fin r, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      i < j → AnalyticAt ℂ (Λ i j) (b + n * ((ν₀ + z • v) i - (ν₀ + z • v) j)) := by
    intro i j
    by_cases hij : i < j
    · have h0 := (hΛ i j hij).eventually_analyticAt (Set.mem_univ (b + n * (ν₀ i - ν₀ j)))
      rw [eventually_nhdsWithin_iff] at h0
      have hvij : v i - v j ≠ 0 := by
        simp only [v, sub_ne_zero, ne_eq, Nat.cast_inj]
        exact Fin.val_ne_of_ne (ne_of_lt hij)
      have hL : Tendsto (fun z : ℂ => b + n * ((ν₀ + z • v) i - (ν₀ + z • v) j))
          (𝓝[≠] (0 : ℂ)) (𝓝 (b + n * (ν₀ i - ν₀ j))) := by
        have hc : Continuous fun z : ℂ => b + n * ((ν₀ + z • v) i - (ν₀ + z • v) j) := by
          fun_prop
        simpa using (hc.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
      filter_upwards [hL.eventually h0, self_mem_nhdsWithin] with z hz hz0 _
      refine hz ⟨Set.mem_univ _, ?_⟩
      intro heq
      have hz0' : z ≠ 0 := hz0
      have : (n : ℂ) * (z * (v i - v j)) = 0 := by
        have heq' := Set.mem_singleton_iff.mp heq
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at heq'
        linear_combination heq'
      rcases mul_eq_zero.mp this with h | h
      · exact NeZero.ne (n : ℂ) h
      · rcases mul_eq_zero.mp h with h' | h'
        · exact hz0' h'
        · exact hvij h'
    · exact Eventually.of_forall fun z h => absurd h hij
  have hall : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ i j : Fin r, i < j →
      AnalyticAt ℂ (Λ i j) (b + n * ((ν₀ + z • v) i - (ν₀ + z • v) j)) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => hpair i j
  have hcont : Tendsto (fun z : ℂ => ν₀ + z • v) (𝓝[≠] 0) (𝓝 ν₀) := by
    have hc : Continuous (fun z : ℂ => ν₀ + z • v) := by fun_prop
    simpa using (hc.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds
  obtain ⟨z, hzt, hz⟩ := ((hcont.eventually ht).and hall).exists
  exact ⟨ν₀ + z • v, hzt, hz⟩

/-- A family `H ν g`, holomorphic in `ν` on an open set `W` and bounded on `W × C` for every compact
`C`, whose members `H ν` are continuous for `ν` in a set accumulating at `ν₀ ∈ W`, has a continuous
member `H ν₀`, in a weakly locally compact space. The members converge to `H ν₀` uniformly on
compact sets by the Cauchy estimate. -/
theorem continuous_of_locallyUniform {X : Type*} [TopologicalSpace X] [WeaklyLocallyCompactSpace X]
    {H : (Fin r → ℂ) → X → ℂ} {W S : Set (Fin r → ℂ)} (hWo : IsOpen W) {ν₀ : Fin r → ℂ}
    (hν₀ : ν₀ ∈ W) (hH : ∀ g, DifferentiableOn ℂ (fun ν => H ν g) W)
    (hbd : ∀ C : Set X, IsCompact C → ∃ M : ℝ, ∀ ν ∈ W, ∀ g ∈ C, ‖H ν g‖ ≤ M)
    (hS : ∀ ν ∈ S, Continuous (H ν)) (hcl : ν₀ ∈ closure S) : Continuous (H ν₀) := by
  rw [continuous_iff_continuousAt]
  intro g₀
  obtain ⟨C, hCc, hCn⟩ := exists_compact_mem_nhds g₀
  obtain ⟨M, hM⟩ := hbd C hCc
  obtain ⟨ρ, hρ, hρW⟩ := Metric.isOpen_iff.mp hWo ν₀ hν₀
  -- A Lipschitz bound on `ball ν₀ (ρ / 2)`, uniform in `g ∈ C`.
  have hlip : ∀ g ∈ C, ∀ ν ∈ ball ν₀ (ρ / 2),
      ‖H ν g - H ν₀ g‖ ≤ (M / (ρ / 4)) * ‖ν - ν₀‖ := by
    intro g hg ν hν
    have hderiv : ∀ y ∈ ball ν₀ (ρ / 2), ‖fderiv ℂ (fun ν => H ν g) y‖ ≤ M / (ρ / 4) := by
      intro y hy
      have hsub : ball y (ρ / 2) ⊆ W := by
        intro z hz
        apply hρW
        rw [mem_ball] at hy hz ⊢
        calc dist z ν₀ ≤ dist z y + dist y ν₀ := dist_triangle _ _ _
          _ < ρ / 2 + ρ / 2 := add_lt_add hz hy
          _ = ρ := by ring
      exact norm_fderiv_le_of_forall_norm_le (by positivity) (by linarith) ((hH g).mono hsub)
        (fun z hz => hM z (hsub hz) g hg)
    have hdiff : ∀ y ∈ ball ν₀ (ρ / 2), DifferentiableAt ℂ (fun ν => H ν g) y := by
      intro y hy
      exact ((hH g).mono ((ball_subset_ball (by linarith)).trans hρW)).differentiableAt
        (isOpen_ball.mem_nhds hy)
    have := (convex_ball ν₀ (ρ / 2)).norm_image_sub_le_of_norm_fderiv_le hdiff hderiv
      (mem_ball_self (by positivity)) hν
    simpa using this
  -- Uniform convergence on `C` along `S`.
  have hne : (𝓝[S] ν₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hunif : TendstoUniformlyOn (fun ν g => H ν g) (H ν₀) (𝓝[S] ν₀) C := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hball : ∀ᶠ ν in 𝓝[S] ν₀, ν ∈ ball ν₀ (ρ / 2) ∧
        (M / (ρ / 4)) * ‖ν - ν₀‖ < ε := by
      apply nhdsWithin_le_nhds
      have h1 : ∀ᶠ ν in 𝓝 ν₀, ν ∈ ball ν₀ (ρ / 2) := isOpen_ball.mem_nhds (mem_ball_self (by
        positivity))
      have hcont : Continuous fun ν : Fin r → ℂ => (M / (ρ / 4)) * ‖ν - ν₀‖ := by fun_prop
      have h2 : ∀ᶠ ν in 𝓝 ν₀, (M / (ρ / 4)) * ‖ν - ν₀‖ < ε := by
        have := hcont.tendsto ν₀
        simp only [sub_self, norm_zero, mul_zero] at this
        exact this.eventually (gt_mem_nhds hε)
      exact h1.and h2
    filter_upwards [hball] with ν hν g hg
    rw [dist_comm, dist_eq_norm]
    exact (hlip g hg ν hν.1).trans_lt hν.2
  have hcontOn : ContinuousOn (H ν₀) C := by
    refine hunif.continuousOn (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with ν hν
    exact (hS ν hν).continuousOn
  exact hcontOn.continuousAt hCn

end Analysis

section Haar

variable (K : Type u) [Field K] [NumberField K]

/-- There is an additive Haar measure on `𝔸_K` for which `𝔸_K / K` has volume one: a positive
multiple of any additive Haar measure, normalized on the fundamental domain
`adeleCovolumeDomain K`. -/
theorem exists_isCovolumeOneAdeleHaar :
    ∃ μ : @Measure (Adeles K) (borel (Adeles K)), IsCovolumeOneAdeleHaar μ := by
  let : MeasurableSpace (Adeles K) := borel _
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  have : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
  have : T2Space (Adeles K) := adeles_t2Space K
  have : Countable (principalAdeles K) := by
    let := numberField_countable K
    exact Set.countable_range (Langlands.Global.diagonal K) |>.to_subtype
  let μ₀ : Measure (Adeles K) := Measure.addHaar
  have hF := isAddFundamentalDomain_adeleCovolumeDomain K μ₀
  have hne : μ₀ (adeleCovolumeDomain K) ≠ 0 := hF.measure_ne_zero (NeZero.ne μ₀)
  have htop : μ₀ (adeleCovolumeDomain K) ≠ ⊤ :=
    ((measure_mono subset_closure).trans_lt
      (isCompact_closure_adeleCovolumeDomain K).measure_lt_top).ne
  refine ⟨(μ₀ (adeleCovolumeDomain K))⁻¹ • μ₀, ?_, adeleCovolumeDomain K, ?_, ?_⟩
  · exact Measure.IsAddHaarMeasure.smul μ₀ (ENNReal.inv_ne_zero.mpr htop)
      (ENNReal.inv_ne_top.mpr hne)
  · exact hF.mono (Measure.smul_absolutelyContinuous)
  · rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne htop]

end Haar

section Domain

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E] [TopologicalSpace E]

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : MeasurableSpace (FullUpper (Adeles K) r) := borel _
private local instance : BorelSpace (FullUpper (Adeles K) r) := ⟨rfl⟩

/-- The integral `∫_{x ∈ D} Φ(l(x) g) ψ(-∑ᵢ x_{i,i+1}) dx` over the fundamental domain
`D = patternAdeleDomain K fullUpperPattern fullUpperTransitive` of `N(K)` in `N(𝔸_K)`, for the
entry measure built from `μ`. By `borelWhittakerCoefficient_eq_patternIntegral` it is the
Whittaker coefficient of `Φ` at `g` when `Φ` is continuous and left invariant under `l(N(K))`. -/
def borelWhittakerDomainIntegral (l : upperUnipotent r (Adeles K) →* E)
    (ψ : AddChar (Adeles K) Circle) (μ : Measure (Adeles K)) (Φ : E → ℂ) (g : E) : ℂ :=
  ∫ x in patternAdeleDomain K fullUpperPattern fullUpperTransitive,
    Φ (l x.val * g) * ((ψ (-simpleRootEntrySum x.val.val.val) : Circle) : ℂ)
    ∂(patternAdeleMeasure K fullUpperPattern fullUpperTransitive μ)

omit [TopologicalSpace E] in
/-- Scalars come out of the domain integral. -/
theorem borelWhittakerDomainIntegral_const_mul (l : upperUnipotent r (Adeles K) →* E)
    (ψ : AddChar (Adeles K) Circle) (μ : Measure (Adeles K)) (a : ℂ) (Φ : E → ℂ) (g : E) :
    borelWhittakerDomainIntegral l ψ μ (fun e => a * Φ e) g =
      a * borelWhittakerDomainIntegral l ψ μ Φ g := by
  unfold borelWhittakerDomainIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [mul_assoc]

/-- **Holomorphy of the domain integral.** Let `H ν g` be holomorphic in `ν` on an open set `W`,
bounded on `W × C` for every compact `C`, and continuous in `g` for `ν` in a set `S` whose
intersection with `W` is dense in `W`. Then `ν ↦ ∫_{x ∈ D} H ν (l(x) g) ψ(-∑ᵢ x_{i,i+1}) dx` is
holomorphic on `W`. -/
theorem differentiableOn_borelWhittakerDomainIntegral [ContinuousMul E] {m : ℕ}
    (l : upperUnipotent r (Adeles K) →* E) (hc : Continuous l) (ψ : AddChar (Adeles K) Circle)
    (hψ : Continuous ψ) (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    {H : (Fin m → ℂ) → E → ℂ} {W S : Set (Fin m → ℂ)} (hWo : IsOpen W)
    (hH : ∀ g, DifferentiableOn ℂ (fun ν => H ν g) W)
    (hbd : ∀ C : Set E, IsCompact C → ∃ M : ℝ, ∀ ν ∈ W, ∀ g ∈ C, ‖H ν g‖ ≤ M)
    (hS : ∀ ν ∈ S, Continuous (H ν)) (hcl : W ⊆ closure (W ∩ S)) (g : E) :
    DifferentiableOn ℂ (fun ν => borelWhittakerDomainIntegral l ψ μ (H ν) g) W := by
  set D := patternAdeleDomain K fullUpperPattern fullUpperTransitive (r := r) with hDdef
  set m₀ := patternAdeleMeasure K fullUpperPattern fullUpperTransitive (r := r) μ with hm₀
  have hDm : MeasurableSet D := measurableSet_patternAdeleDomain K _ _
  obtain ⟨C₀, hC₀c, hDC₀⟩ := patternAdeleDomain_subset_compact K fullUpperPattern
    fullUpperTransitive (r := r)
  have hlc : Continuous fun x : FullUpper (Adeles K) r => l x.val * g :=
    (hc.comp continuous_subtype_val).mul continuous_const
  obtain ⟨M, hM⟩ := hbd _ (hC₀c.image hlc)
  have hψc : Continuous fun x : FullUpper (Adeles K) r =>
      ((ψ (-simpleRootEntrySum x.val.val.val) : Circle) : ℂ) := by
    refine continuous_subtype_val.comp (hψ.comp (continuous_neg.comp ?_))
    exact continuous_simpleRootEntrySum.comp
      (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val))
  have : IsFiniteMeasure (m₀.restrict D) := by
    refine isFiniteMeasure_restrict.mpr ?_
    rw [hm₀, patternAdeleMeasure_domain K _ _ μ hμ]
    exact ENNReal.one_ne_top
  let F : (Fin m → ℂ) → FullUpper (Adeles K) r → ℂ := fun ν =>
    D.indicator fun x => H ν (l x.val * g) * ((ψ (-simpleRootEntrySum x.val.val.val) : Circle) : ℂ)
  have hrep : (fun ν => borelWhittakerDomainIntegral l ψ μ (H ν) g) =
      fun ν => ∫ x, F ν x ∂(m₀.restrict D) := by
    funext ν
    unfold borelWhittakerDomainIntegral
    rw [← hDdef, ← hm₀]
    rw [setIntegral_indicator hDm, Set.inter_self]
  rw [hrep]
  refine differentiableOn_integral_of_bounded (m₀.restrict D) F hWo ?_ ?_ ?_
  · intro x
    by_cases hx : x ∈ D
    · simp only [F, Set.indicator_of_mem hx]
      exact (hH _).mul_const _
    · simp only [F, Set.indicator_of_notMem hx]
      exact differentiableOn_const _
  · intro ν hν
    have hmeasS : ∀ ν' ∈ S, AEStronglyMeasurable (F ν') (m₀.restrict D) := by
      intro ν' hν'
      refine (Continuous.aestronglyMeasurable ?_).indicator hDm
      exact ((hS ν' hν').comp hlc).mul hψc
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp (hcl hν)
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun k => hmeasS _ (hu k).2)
      (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ D
    · simp only [F, Set.indicator_of_mem hx]
      refine Tendsto.mul_const _ ?_
      exact (((hH _).continuousOn.continuousAt (hWo.mem_nhds hν)).tendsto).comp hlim
    · simp only [F, Set.indicator_of_notMem hx]
      exact tendsto_const_nhds
  · intro K' hK'W _
    refine ⟨max M 0, fun ν hν x => ?_⟩
    by_cases hx : x ∈ D
    · simp only [F, Set.indicator_of_mem hx, norm_mul, Circle.norm_coe, mul_one]
      exact (hM ν (hK'W hν) _ ⟨x, hDC₀ hx, rfl⟩).trans (le_max_left _ _)
    · simp only [F, Set.indicator_of_notMem hx, norm_zero]
      exact le_max_right _ _

/-- The domain integral of a locally uniformly holomorphic family. If `Φ` is locally uniformly
holomorphic near `ν₀` at the points of a dense set `Dom`, with continuous members there, then on
an open neighbourhood `W` of `ν₀` it agrees at the points of `Dom` with a family `H` whose domain
integrals form a holomorphic function on `W`. -/
theorem exists_differentiableOn_borelWhittakerDomainIntegral [ContinuousMul E] {m : ℕ}
    (l : upperUnipotent r (Adeles K) →* E) (hc : Continuous l) (ψ : AddChar (Adeles K) Circle)
    (hψ : Continuous ψ) (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    {Φ : (Fin m → ℂ) → E → ℂ} {Dom : Set (Fin m → ℂ)} {ν₀ : Fin m → ℂ}
    (hΦ : IsLocallyUniformHolomorphicAt Φ Dom ν₀) (hDom : Dense Dom)
    (hcont : ∀ ν ∈ Dom, Continuous (Φ ν)) (g : E) :
    ∃ W : Set (Fin m → ℂ), IsOpen W ∧ ν₀ ∈ W ∧ ∃ H : (Fin m → ℂ) → E → ℂ,
      (∀ ν ∈ W ∩ Dom, Φ ν = H ν) ∧
      DifferentiableOn ℂ (fun ν => borelWhittakerDomainIntegral l ψ μ (H ν) g) W ∧
      (∀ g', DifferentiableOn ℂ (fun ν => H ν g') W) ∧
      (∀ C : Set E, IsCompact C → ∃ M : ℝ, ∀ ν ∈ W, ∀ g' ∈ C, ‖H ν g'‖ ≤ M) := by
  obtain ⟨W₀, hW₀, H, hH, hbd, heq⟩ := hΦ
  have hsub : interior W₀ ⊆ W₀ := interior_subset
  have heqW : ∀ ν ∈ interior W₀ ∩ Dom, Φ ν = H ν := fun ν hν =>
    funext fun g' => heq ν ⟨hsub hν.1, hν.2⟩ g'
  refine ⟨interior W₀, isOpen_interior, mem_interior_iff_mem_nhds.mpr hW₀, H, heqW, ?_,
    fun g' => (hH g').mono hsub, ?_⟩
  · refine differentiableOn_borelWhittakerDomainIntegral l hc ψ hψ μ hμ isOpen_interior
      (fun g' => (hH g').mono hsub) ?_ (S := interior W₀ ∩ Dom) ?_ ?_ g
    · intro C hC
      obtain ⟨M, hM⟩ := hbd C hC
      exact ⟨M, fun ν hν g' hg' => hM ν (hsub hν) g' hg'⟩
    · intro ν hν
      rw [← heqW ν hν]
      exact hcont ν hν.2
    · rw [← Set.inter_assoc, Set.inter_self]
      exact hDom.open_subset_closure_inter isOpen_interior
  · intro C hC
    obtain ⟨M, hM⟩ := hbd C hC
    exact ⟨M, fun ν hν g' hg' => hM ν (hsub hν) g' hg'⟩

end Domain

section Cover

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (NormalizedTwoCocycle.Extension.projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

/-- The adelic upper unitriangular group lifts continuously to the cover given by `D`,
compatibly with the block lifts of `kpNumberFieldUnipotentLiftFamily` and with `σ` on the rational
points. -/
theorem exists_continuous_compatibleBorelLift :
    letI := D.adelicTopology
    ∃ L : upperUnipotent r (Adeles K) →* D.cocycle.Extension, Continuous L ∧
      IsCompatibleBorelLift (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) L ∧
      ∀ x : upperUnipotent r K, L (rationalUpperUnipotent x) = σ x.val := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hn : 0 < n := Nat.pos_of_neZero n
  have hcent : p.ker ≤ Subgroup.center D.cocycle.Extension := fun z hz =>
    Subgroup.mem_center_iff.mpr fun g =>
      (kpNumberFieldAdelicProjection_ker_commute D z (MonoidHom.mem_ker.mp hz) g).symm
  have hpow : ∀ z ∈ p.ker, z ^ n = 1 := fun z hz =>
    kpNumberFieldAdelicProjection_ker_pow D hA z (MonoidHom.mem_ker.mp hz)
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  have hloc := kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ
  let L := borelUnipotentSplitting hcent hpow hn hsurj
  exact ⟨L.val, continuous_borelUnipotentSplitting hn hcent hpow hsurj hloc,
    isCompatibleBorelLift_splitting U hn hcent hpow hsurj,
    borelUnipotentSplitting_rational hn hcent hpow U hsurj⟩

/-- **The reduction.** The uniform analytic properties of the continued Eisenstein series
(`KPEisensteinUniformHolomorphyProperties`), together with the limit of the normalizing product
`∏_{i<j} Λ i j (1 + n(ν_i - ν_j))` at an exceptional quasicharacter, give the continuation and the
residue of the Whittaker coefficients (`KPEisensteinWhittakerContinuationProperties`). -/
theorem kpEisensteinWhittakerContinuationProperties_of_uniform [CompactSpace (AdeleQuotient K)]
    (huni : KPEisensteinUniformHolomorphyProperties D c hOpen hπ hA σ hσ ε)
    (hlim : ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
      IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      IsKPAdelicExceptionalCharacter D c ω →
      ∀ χ : Fin r → Fin r → HeckeCharacter K,
        (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
      ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
      ∃ a : ℝ, 0 < a ∧
        Tendsto
          (fun ν : Fin r → ℂ =>
            ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
              Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)))
          (𝓝[{ν | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))}] 0)
          (𝓝 (a : ℂ))) :
    KPEisensteinWhittakerContinuationProperties D c hOpen hπ hA σ hσ ε := by
  intro ω l hω hl χ hχ Λ hΛ Eis U hEis hmer ψ hψ hψK hψ1 f hf
  let := D.adelicTopology
  have hTG := D.adelic_isTopologicalGroup hOpen
  have hWLC : WeaklyLocallyCompactSpace D.cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  obtain ⟨L, hLc, hL, hLrat⟩ := exists_continuous_compatibleBorelLift D hOpen hπ hA σ hσ
  obtain ⟨μ, hμ⟩ := exists_isCovolumeOneAdeleHaar K
  obtain ⟨ha, hb, hc', hd, he⟩ := huni ω l hω hl χ hχ Λ hΛ Eis U hEis hmer f hf
  have hmer1 := hmer f hf 1
  have hUo : IsOpen U := hmer1.1
  have hUd : Dense U := hmer1.2.1
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ :=
    fun i j hij => (hΛ i j hij).1
  -- The Whittaker coefficient of a continuous invariant function is its domain integral.
  have hW : ∀ φ : D.cocycle.Extension → ℂ, Continuous φ →
      (∀ (γ : RationalGL K r) (g : D.cocycle.Extension), φ (σ γ * g) = φ g) →
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ φ 1 =
        borelWhittakerDomainIntegral L ψ μ φ 1 := by
    intro φ hφc hφi
    exact borelWhittakerCoefficient_eq_patternIntegral _ L ψ hψ hψK φ μ hμ hLc hφc hL
      hLrat (fun x g => by rw [hLrat]; exact hφi _ g) 1
  have hWE : ∀ ν ∈ U,
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
          (Eis ν f) 1 =
        borelWhittakerDomainIntegral L ψ μ (Eis ν f) 1 :=
    fun ν hν => hW _ (ha ν hν).1 (ha ν hν).2
  -- The domains of the normalized identities are dense.
  have hD1 : Dense {ν : Fin r → ℂ | ν ∈ U ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))} :=
    hUd.inter_of_isOpen_left (dense_setOf_forall_analyticAt_affine n 1 hΛm) hUo
  have hD0 : Dense {ν : Fin r → ℂ | ν ∈ U ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))} := by
    have h := hUd.inter_of_isOpen_left (dense_setOf_forall_analyticAt_affine n 0 hΛm) hUo
    simp only [zero_add] at h
    exact h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- Continuation: holomorphy on `U` and local denominators.
    rw [isMeromorphicOn_iff]
    refine ⟨hUo, hUd, ?_, ?_⟩
    · intro ν₀ hν₀
      obtain ⟨W, hWo, hν₀W, H, heqH, hdiff, -, -⟩ :=
        exists_differentiableOn_borelWhittakerDomainIntegral L hLc ψ hψ μ hμ (hb ν₀ hν₀) hUd
          (fun ν hν => (ha ν hν).1) 1
      refine (DifferentiableAt.congr_of_eventuallyEq
        (hdiff.differentiableAt (hWo.mem_nhds hν₀W)) ?_).differentiableWithinAt
      filter_upwards [inter_mem (hWo.mem_nhds hν₀W) (hUo.mem_nhds hν₀)] with ν hν
      rw [hWE ν hν.2, heqH ν hν]
    · intro s₀
      obtain ⟨d, hda, hdne, hunif⟩ := hc' s₀
      obtain ⟨W, hWo, hs₀W, H, heqH, hdiff, -, -⟩ :=
        exists_differentiableOn_borelWhittakerDomainIntegral L hLc ψ hψ μ hμ hunif hUd
          (fun ν hν => continuous_const.mul (ha ν hν).1) 1
      obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.mp
        (inter_mem (hWo.mem_nhds hs₀W) hda.eventually_analyticAt)
      refine ⟨ball s₀ ε₁, isOpen_ball, (convex_ball s₀ ε₁).isConnected (nonempty_ball.2 hε₁),
        mem_ball_self hε₁, d, fun ν => borelWhittakerDomainIntegral L ψ μ (H ν) 1, ?_, ?_,
        hdiff.mono fun z hz => (hball hz).1, ?_⟩
      · intro z hz
        exact (hball hz).2.differentiableAt.differentiableWithinAt
      · by_contra hcon
        apply hdne
        filter_upwards [ball_mem_nhds s₀ hε₁] with z hz
        by_contra h
        exact hcon ⟨z, hz, h⟩
      · intro z hz
        rw [hWE z hz.1, ← borelWhittakerDomainIntegral_const_mul,
          heqH z ⟨(hball hz.2).1, hz.1⟩]
  · -- Holomorphy of the normalized coefficient in the closed positive chamber.
    intro ν₀ hdom hT
    obtain ⟨W, hWo, hν₀W, H, heqH, hdiff, -, -⟩ :=
      exists_differentiableOn_borelWhittakerDomainIntegral L hLc ψ hψ μ hμ (hd ν₀ hdom hT) hD1
        (fun ν hν => continuous_const.mul (ha ν hν.1).1) 1
    refine ⟨W, hWo.mem_nhds hν₀W, fun ν => borelWhittakerDomainIntegral L ψ μ (H ν) 1, hdiff, ?_⟩
    intro ν hν hanal
    rw [hWE ν hν.2, ← borelWhittakerDomainIntegral_const_mul, heqH ν ⟨hν.1, hν.2, hanal⟩]
  · -- The residue.
    intro hexc θ hθ
    obtain ⟨a, ha0, hPa⟩ := hlim ω l hω hl hexc χ hχ Λ hΛ
    obtain ⟨W, hWo, h0W, H, heqH, hdiff, hHd, hHb⟩ :=
      exists_differentiableOn_borelWhittakerDomainIntegral L hLc ψ hψ μ hμ (he hexc θ hθ) hD0
        (fun ν hν => continuous_const.mul (ha ν hν.1).1) 1
    have hne := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛm hUd
    set S₀ := {ν : Fin r → ℂ | ν ∈ U ∧
      ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))} with hS₀
    have hevW : ∀ᶠ ν in 𝓝[S₀] (0 : Fin r → ℂ), ν ∈ W ∩ S₀ :=
      Filter.mem_of_superset (inter_mem_nhdsWithin S₀ (hWo.mem_nhds h0W))
        (fun ν hν => ⟨hν.2, hν.1⟩)
    have hc0 : ∀ x, Tendsto (fun ν => H ν x) (𝓝[S₀] 0) (𝓝 (H 0 x)) := fun x =>
      ((hHd x).continuousOn.continuousAt (hWo.mem_nhds h0W)).tendsto.mono_left
        nhdsWithin_le_nhds
    have hθH : θ f = H 0 := by
      funext g
      refine tendsto_nhds_unique (hθ f hf g) ((hc0 g).congr' ?_)
      filter_upwards [hevW] with ν hν
      exact (congrFun (heqH ν hν) g).symm
    have hcl : (0 : Fin r → ℂ) ∈ closure (W ∩ S₀) := by
      rw [mem_closure_iff_nhdsWithin_neBot,
        nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds h0W))]
      exact hne
    have hH0c : Continuous (H 0) :=
      continuous_of_locallyUniform hWo h0W hHd hHb (S := W ∩ S₀)
        (fun ν hν => by rw [← heqH ν hν]; exact continuous_const.mul (ha ν hν.2.1).1) hcl
    have hH0i : ∀ (γ : RationalGL K r) (g : D.cocycle.Extension), H 0 (σ γ * g) = H 0 g := by
      intro γ g
      refine tendsto_nhds_unique (hc0 (σ γ * g)) ((hc0 g).congr' ?_)
      filter_upwards [hevW] with ν hν
      rw [← heqH ν hν]
      simp only [(ha ν hν.2.1).2]
    have hWθ : borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
        (θ f) 1 = borelWhittakerDomainIntegral L ψ μ (H 0) 1 := by
      rw [hθH]
      exact hW _ hH0c hH0i
    have hPa' : Tendsto
        (fun ν : Fin r → ℂ => ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
          Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)))
        (𝓝[{ν | ν ∈ U ∧ ∀ i j : Fin r, i < j →
          AnalyticAt ℂ (Λ i j) (n * (ν i - ν j)) ∧
            AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))}] 0) (𝓝 (a : ℂ)) :=
      hPa.mono_left (nhdsWithin_mono _ fun ν hν i j hij => (hν.2 i j hij).2)
    refine ⟨a, ha0, hPa', ?_⟩
    rw [hWθ]
    have hI : Tendsto (fun ν => borelWhittakerDomainIntegral L ψ μ (H ν) 1)
        (𝓝 (0 : Fin r → ℂ)) (𝓝 (borelWhittakerDomainIntegral L ψ μ (H 0) 1)) :=
      (hdiff.continuousOn.continuousAt (hWo.mem_nhds h0W)).tendsto
    refine (hPa'.mul (hI.mono_left nhdsWithin_le_nhds)).congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hWo.mem_nhds h0W)]
      with ν hν hνW
    have hν0 : ν ∈ W ∩ S₀ := ⟨hνW, hν.1, fun i j hij => (hν.2 i j hij).1⟩
    rw [hWE ν hν.1, ← heqH ν hν0, borelWhittakerDomainIntegral_const_mul]
    ring

end Cover

/-- **The reduction of Theorem II.2.3, parts 1 and 3, to the uniform properties.** For the cover
of Kazhdan and Patterson built from their Hilbert symbol, the uniform analytic properties of the
continued Eisenstein series (`KPEisensteinUniformHolomorphyStatement`) imply the continuation and
the residue of their Whittaker coefficients (`KPEisensteinWhittakerContinuationStatement`). The
limit of the normalizing product is `kpWeil_tendsto_normalizingProduct`. -/
theorem kpEisensteinWhittakerContinuationStatement_of_uniform
    (h : KPEisensteinUniformHolomorphyStatement.{u}) :
    KPEisensteinWhittakerContinuationStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  refine kpEisensteinWhittakerContinuationProperties_of_uniform _ c hOpen hπ _ _ _ ε
    (h K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε) ?_
  intro ω l _ _ hexc χ hχ Λ hΛ
  exact kpWeil_tendsto_normalizingProduct hζ c hc ρ hJ s hs hcoeff ω hexc χ hχ Λ hΛ

end Langlands.KazhdanPatterson
