import Langlands.Covering.KazhdanPatterson.KPCompactScalarBounds
import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerUniformReduction

/-! # Integrating scalar continuations on the Whittaker domain -/

noncomputable section
set_option autoImplicit false
open Filter Set Metric MeasureTheory
open Langlands.Analysis Langlands.Analysis.Meromorphic Langlands.Analysis.SeveralComplex
open scoped Manifold Topology

namespace Langlands.Analysis.Meromorphic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {U : Set E}

/-- At every locally bounded point, take the limit from the regular set.
This is the scalar division argument of `KPResidueContinuation`. -/
theorem differentiableAt_limUnder_of_meromorphic_bound {f : E → ℂ}
    (hf : IsMeromorphicOn 𝓘(ℂ,E) f U) {x : E}
    (hb : ∃ M : ℝ, ∀ᶠ z in 𝓝[U] x, ‖f z‖ ≤ M) :
    DifferentiableAt ℂ (fun y => limUnder (𝓝[U] y) f) x := by
  obtain ⟨ho,hd,hf',h⟩ := isMeromorphicOn_iff.mp hf
  obtain ⟨W,hw,hwc,hx,d,b,hd',hne,hb',he⟩ := h x
  have hg : ¬ d =ᶠ[𝓝 x] 0 := by
    intro h0
    obtain ⟨a,ha,hn⟩ := hne
    exact hn (eqOn_zero_of_isPreconnected_of_eventuallyEq_zero hd' hw hwc.2 hx h0 ha)
  obtain ⟨S,hs,hxs,_,H,hH,_,hEq,_⟩ := exists_uniform_extension_of_division
    (num := fun z (_ : Unit) => b z) (Q := fun z _ => f z) hw hx ho hd hd' hg
    (fun _ => hb') (fun _ => hf'.continuousOn.mono inter_subset_right)
    (fun z hz _ => he z ⟨hz.2,hz.1⟩) (fun _ => hb)
  refine ((hH ()).differentiableAt (hs.mem_nhds hxs)).congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds hxs] with y hy
  have : NeBot (𝓝[U] y) := mem_closure_iff_nhdsWithin_neBot.mp (hd y)
  apply Tendsto.limUnder_eq
  refine (((hH ()).differentiableAt (hs.mem_nhds hy)).continuousAt.continuousWithinAt
    (s := U)).tendsto.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hs.mem_nhds hy), self_mem_nhdsWithin] with z hz hu
  exact (hEq z ⟨hz,hu⟩ ()).symm

/-- Holomorphic continuation of the integral near a point of uniform boundedness. -/
theorem integral_extension_of_meromorphic_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {r : ℕ} {U : Set (Fin r → ℂ)} (hd : Dense U)
    (F : (Fin r → ℂ) → α → ℂ) (hm : ∀ a, IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun z => F z a) U)
    (ha : ∀ z ∈ U, AEStronglyMeasurable (F z) μ) {x : Fin r → ℂ}
    (hb : ∃ M : ℝ, ∀ᶠ z in 𝓝[U] x, ∀ a, ‖F z a‖ ≤ M) :
    ∃ V : Set (Fin r → ℂ), IsOpen V ∧ x ∈ V ∧ ∃ H, DifferentiableOn ℂ H V ∧
      EqOn H (fun z => ∫ a, F z a ∂μ) (V ∩ U) := by
  obtain ⟨M,hM⟩ := hb
  obtain ⟨V,hV,hVo,hx⟩ := _root_.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp hM)
  let G (z : Fin r → ℂ) (a : α) := limUnder (𝓝[U] z) (fun w => F w a)
  have he (z) (hz : z ∈ U) : G z = F z := by
    funext a
    have : NeBot (𝓝[U] z) := mem_closure_iff_nhdsWithin_neBot.mp (hd z)
    exact ((isMeromorphicOn_iff.mp (hm a)).2.2.1.continuousOn z hz).tendsto.limUnder_eq
  have hG (a) : DifferentiableOn ℂ (fun z => G z a) V := by
    intro z hz
    refine (differentiableAt_limUnder_of_meromorphic_bound (hm a) ⟨M,?_⟩).differentiableWithinAt
    exact eventually_nhdsWithin_iff.mpr ((hVo.eventually_mem hz).mono fun w hw hu => hV hw hu a)
  refine ⟨V,hVo,hx,fun z => ∫ a, G z a ∂μ,?_,fun z hz => by dsimp only; rw [he z hz.2]⟩
  refine differentiableOn_integral_of_bounded μ G hVo hG ?_ ?_
  · intro z hz
    obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (hd z)
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun i => G (u i))
      (fun i => by rw [he _ (hu i)]; exact ha _ (hu i)) (Eventually.of_forall fun a => ?_)
    exact (((hG a).differentiableAt (hVo.mem_nhds hz)).continuousAt.tendsto).comp ht
  · intro K hK _
    refine ⟨M,fun z hz a => ?_⟩
    have : NeBot (𝓝[U] z) := mem_closure_iff_nhdsWithin_neBot.mp (hd z)
    have ht := ((hG a).differentiableAt (hVo.mem_nhds (hK hz))).continuousAt.norm
    refine le_of_tendsto (ht.continuousWithinAt (s := U)).tendsto ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds (hK hz)),self_mem_nhdsWithin]
      with w hw hu
    rw [he w hu]
    exact hV hw hu a

end Langlands.Analysis.Meromorphic

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear NumberField
universe u v

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E] [TopologicalSpace E]

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : MeasurableSpace (FullUpper (Adeles K) r) := borel _
private local instance : BorelSpace (FullUpper (Adeles K) r) := ⟨rfl⟩

/-- The domain integral extends off local divisors. A scalar normalizer with pointwise limits
and local compact bounds permits passage to the limit under this integral. -/
theorem regularOffDivisors_whittakerDomain [ContinuousMul E] {m : ℕ}
    (l : upperUnipotent r (Adeles K) →* E) (hc : Continuous l) (ψ : AddChar (Adeles K) Circle)
    (hψ : Continuous ψ) (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    (H : (Fin m → ℂ) → E → ℂ) (U V : Set (Fin m → ℂ)) (hV : V ⊆ U)
    (N : (Fin m → ℂ) → ℂ) (R : E → ℂ)
    (hm : ∀ b, IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) (fun z => H z b) U)
    (hlim : ∀ b, Tendsto (fun z => N z * H z b) (𝓝[V] 0) (𝓝 (R b)))
    (hcont : ∀ z ∈ U, Continuous (H z))
    (hb : ∀ C : Set E, IsCompact C →
      (∀ x, OffDivisorAt x (fun y => ∃ M : ℝ, ∀ᶠ z in 𝓝[U] y, ∀ b ∈ C, ‖H z b‖ ≤ M)) ∧
      (∀ y ∈ U, ∃ M : ℝ, ∀ᶠ z in 𝓝[U] y, ∀ b ∈ C, ‖H z b‖ ≤ M) ∧
      (∃ M : ℝ, ∀ᶠ z in 𝓝[V] 0, ∀ b ∈ C, ‖N z * H z b‖ ≤ M)) (g : E) :
    RegularOffDivisors (fun z => borelWhittakerDomainIntegral l ψ μ (H z) g) U ∧
    Tendsto (fun z => N z * borelWhittakerDomainIntegral l ψ μ (H z) g) (𝓝[V] 0)
      (𝓝 (borelWhittakerDomainIntegral l ψ μ R g)) := by
  set D := patternAdeleDomain K fullUpperPattern fullUpperTransitive (r := r) with hDdef
  set m₀ := patternAdeleMeasure K fullUpperPattern fullUpperTransitive (r := r) μ with hm₀
  have hDm : MeasurableSet D := measurableSet_patternAdeleDomain K _ _
  obtain ⟨C₀, hC₀c, hDC₀⟩ := patternAdeleDomain_subset_compact K fullUpperPattern
    fullUpperTransitive (r := r)
  have hlc : Continuous fun x : FullUpper (Adeles K) r => l x.val * g :=
    (hc.comp continuous_subtype_val).mul continuous_const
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
  obtain ⟨ho,hu,M,hM⟩ := hb _ (hC₀c.image hlc)
  have hmeas (z) (hz : z ∈ U) : AEStronglyMeasurable (F z) (m₀.restrict D) := by
    refine (Continuous.aestronglyMeasurable ?_).indicator hDm
    exact ((hcont z hz).comp hlc).mul hψc
  have hd := (hm g).2.1
  have hFm (x) : IsMeromorphicOn 𝓘(ℂ, Fin m → ℂ) (fun z => F z x) U := by
    by_cases hx : x ∈ D
    · simp only [F,Set.indicator_of_mem hx]
      exact (hm _).mul_const _
    · simp only [F,Set.indicator_of_notMem hx]
      exact isMeromorphicOn_zero_of_isOpen_dense (hm g).1 hd
  have hext (y) (hy : ∃ L : ℝ, ∀ᶠ z in 𝓝[U] y,
      ∀ b ∈ (fun x : FullUpper (Adeles K) r => l x.val * g) '' C₀, ‖H z b‖ ≤ L) :
      ∃ W, IsOpen W ∧ y ∈ W ∧ ∃ P, DifferentiableOn ℂ P W ∧
        EqOn P (fun z => borelWhittakerDomainIntegral l ψ μ (H z) g) (W ∩ U) := by
    rw [hrep]
    obtain ⟨L,hL⟩ := hy
    refine integral_extension_of_meromorphic_bound _ hd F hFm hmeas ⟨max L 0,?_⟩
    filter_upwards [hL] with z hz x
    by_cases hx : x ∈ D
    · simp only [F,Set.indicator_of_mem hx,norm_mul,Circle.norm_coe,mul_one]
      exact (hz _ ⟨x,hDC₀ hx,rfl⟩).trans (le_max_left _ _)
    · simp only [F,Set.indicator_of_notMem hx,norm_zero,le_max_iff,le_refl,or_true]
  refine ⟨⟨?_,fun x => (ho x).mono hext⟩,?_⟩
  · intro y hy
    obtain ⟨W,hW,hyW,P,hP,he⟩ := hext y (hu y hy)
    refine ((hP.differentiableAt (hW.mem_nhds hyW)).continuousAt.continuousWithinAt
      (s := U)).congr_of_eventuallyEq ?_ (he ⟨hyW,hy⟩).symm
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hyW),self_mem_nhdsWithin] with z hz hzu
    exact (he ⟨hz,hzu⟩).symm
  · let G (x : FullUpper (Adeles K) r) := R (l x.val * g) *
      ((ψ (-simpleRootEntrySum x.val.val.val) : Circle) : ℂ)
    have heq : (fun z => N z * borelWhittakerDomainIntegral l ψ μ (H z) g) =
        fun z => ∫ x, N z * F z x ∂(m₀.restrict D) := by
      funext z
      rw [integral_const_mul, ← congrFun hrep z]
    rw [heq]
    change Tendsto _ _ (𝓝 (∫ x, G x ∂(m₀.restrict D)))
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (hmeas z (hV hz)).const_mul _
    · filter_upwards [hM] with z hz
      filter_upwards [ae_restrict_mem hDm] with x hx
      simp only [F,Set.indicator_of_mem hx,← mul_assoc,norm_mul,
        Circle.norm_coe,mul_one]
      simpa only [norm_mul] using hz _ ⟨x,hDC₀ hx,rfl⟩
    · filter_upwards [ae_restrict_mem hDm] with x hx
      simp only [F,G,Set.indicator_of_mem hx,← mul_assoc]
      exact (hlim _).mul_const _

end Langlands.KazhdanPatterson
