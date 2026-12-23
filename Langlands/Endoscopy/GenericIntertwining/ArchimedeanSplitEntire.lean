import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitStep
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEntire
import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive

/-! # Recovering the split step from entire Jacquet families -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.LinearLieGroup Langlands.HarmonicAnalysis
  MeasureTheory Filter RootFourier

universe u v b

variable {F : Type*} [NontriviallyNormedField F] [MeasurableSpace F]
  {ψ : UnitaryAdditiveCharacter F} {μ : AdditiveHaarMeasure F}

/-- At an integrable section the continued scalar Jacquet value equals the ordinary one. -/
theorem RootFourier.Split.Continuation.source [BorelSpace F] {g : SL2.G F → ℂ} {J : ℂ → ℂ}
    (h : Split.Continuation ψ μ g Split.height J) (hg : Continuous g)
    (hi : Integrable (g ∘ SL2.chart) μ.measure) : J 0 = SL2.omega ψ μ g := by
  let A := fun x => g (SL2.chart x) * ψ.complex (-x)
  have hm : Measurable A := ((hg.comp SL2.continuous_chart).mul
    (ψ.continuous_complex.comp continuous_neg)).measurable
  have ha : Integrable A μ.measure := by
    refine hi.mono hm.aestronglyMeasurable (.of_forall fun x => ?_)
    simp only [A, norm_mul, ψ.norm_complex, mul_one, Function.comp_apply, le_refl]
  have hb : DifferenceBounds μ.measure A (fun _ => 0) Split.height Split.height := by
    refine ⟨hm, measurable_const, Split.continuous_height.measurable,
      Split.continuous_height.measurable, Split.height_nonneg, Split.height_nonneg, ?_, ?_⟩
    · simpa using ha
    · simp
  obtain ⟨p, hp, he⟩ := h.agree
  have heq := hb.boundary h.analytic h.boundary hp (by
    filter_upwards [he] with z hz
    simpa only [DifferenceBounds.integrand, mul_zero, sub_zero, A, Split.damped] using hz.2)
  simpa only [A, sub_zero, SL2.omega] using heq

namespace SmoothModel

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q : ParabolicPair R}
  {ι : SL2.G F →ₜ* G} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {U : Subgroup G} {χ : U →* ℂˣ}

/-- A positive direction inducing the squared row length deformation on a root chart. -/
structure SplitDirection (ι : SL2.G F →ₜ* G) (P : ParabolicPair R) where
  δ : P.ComplexDual
  pos : δ ∈ P.positiveConeTranslate 0
  height : ∀ x, δ (P.iwasawaHeight (ι (SL2.chart x))⁻¹) = (Split.height x : ℂ)

omit [MeasurableSpace F] in
theorem positive_ray (ν δ : P.ComplexDual) (hd : δ ∈ P.positiveConeTranslate 0) (c : ℝ) :
    ∀ᶠ t : ℝ in atTop, ν + (t : ℂ) • δ ∈ P.positiveConeTranslate c := by
  unfold ParabolicPair.positiveConeTranslate
  simp only [Set.mem_ofPred_eq]
  apply (eventually_all_finite P.positiveRoots_finite).mpr
  intro α hα
  by_cases he : ∃ H, P.IsTraceDual α H
  · obtain ⟨H, hH⟩ := he
    have ht : Tendsto (fun t : ℝ => t * (δ H).re) atTop atTop :=
      tendsto_id.atTop_mul_const (hd α hα H hH)
    filter_upwards [ht.eventually (eventually_gt_atTop (c - (ν H).re))] with t h H' hH'
    rw [hH'.unique hH]
    change c < (ν H + (t : ℂ) * δ H).re
    simpa only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using (sub_lt_iff_lt_add'.mp h)
  · exact Eventually.of_forall fun _ H hH => (he ⟨H, hH⟩).elim

variable [MeasurableSpace G] {a : JacquetCell U} {ω : Module.Dual ℂ σ.Space}
  {Ω : ∀ x, Whittaker.functionals U χ (Ind P σ x)}

omit [MeasurableSpace F] in
theorem SplitDirection.continues (d : SplitDirection ι P) (h : EntireJacquet a χ σ ω Ω)
    (ν : P.ComplexDual) :
    ∃ A, (∃ z ∈ A, 0 < z.re) ∧ Continues a χ σ (fun z => ν + z • d.δ) ω
      (fun z => Ω (ν + z • d.δ)) Set.univ A := by
  obtain ⟨c, hc⟩ := h.restrict
  obtain ⟨t, ht, ht'⟩ := ((positive_ray ν d.δ d.pos c).and (eventually_gt_atTop 0)).exists
  let p := fun z : ℂ => ν + z • d.δ
  exact ⟨p ⁻¹' P.positiveConeTranslate c, ⟨t, ht, ht'⟩, hc p ⟨ν, d.δ, rfl⟩ ⟨t, ht⟩⟩

/-- Measurability transfers from one convergence point by a flat change of exponent. -/
theorem EntireJacquet.measurable_integrand [OpensMeasurableSpace G]
    (h : EntireJacquet a χ σ ω Ω) {ν : P.ComplexDual} (f : P.normalizedInductionSmooth σ ν) :
    AEStronglyMeasurable (integrand a χ ω f) a.μ := by
  obtain ⟨t, ht⟩ := h.chamber
  obtain ⟨x, hx⟩ := P.nonempty_positiveConeTranslate t
  let f' := flatTransport σ ν x f
  have hm := (ht x hx f').1.aestronglyMeasurable
  have he : integrand a χ ω f = fun n : a.domain =>
      Complex.exp ((x - ν) (P.iwasawaHeight (n.val⁻¹ * a.long))) * integrand a χ ω f' n := by
    conv_lhs => rw [show f = flatTransport σ x ν f' by simp [f']]
    funext n
    simp only [integrand, flatTransport_apply, map_smul, smul_eq_mul, mul_assoc]
  rw [he]
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  have hc : Continuous (fun n : a.domain => (x - ν) (P.iwasawaHeight (n.val⁻¹ * a.long))) :=
    (show P.splitPart →ₗ[ℝ] ℂ from x - ν).continuous_of_finiteDimensional.comp
      (P.continuous_iwasawaHeight.comp (continuous_subtype_val.inv.mul continuous_const))
  exact (Complex.continuous_exp.comp hc).aestronglyMeasurable.mul hm

omit [MeasurableSpace G] in
private theorem at_origin {ν : P.ComplexDual} (δ : P.ComplexDual)
    (Ω : ∀ x, Whittaker.functionals U χ (Ind P σ x)) (f : P.normalizedInductionSmooth σ ν) :
    (Ω (ν + (0 : ℂ) • δ)).val (flatTransport σ ν (ν + (0 : ℂ) • δ) f) = (Ω ν).val f := by
  have he : ν + (0 : ℂ) • δ = ν := by rw [zero_smul, add_zero]
  exact (congrArg (fun x => (Ω x).val (flatTransport σ ν x f)) he).trans
    (congrArg (Ω ν).val (flatTransport_self σ ν f))

variable [BorelSpace F] [OpensMeasurableSpace G] {ℓ : σ.Space →L[ℂ] ℂ} {ν : P.ComplexDual}

theorem SplitDirection.integral (d : SplitDirection ι P) (b : SplitCell ι ψ μ a χ)
    (h : EntireJacquet a χ σ ℓ.toLinearMap Ω) (f : P.normalizedInductionSmooth σ ν)
    (hi : Integrable (splitRead ι ℓ f ∘ SL2.chart) μ.measure) :
    Integrable (integrand a χ ℓ.toLinearMap f) a.μ ∧
      (∫ n, integrand a χ ℓ.toLinearMap f n ∂a.μ) = (Ω ν).val f := by
  have hh : Integrable (integrand a χ ℓ.toLinearMap f) a.μ := by
    have hm := h.measurable_integrand f
    apply (b.measure.integrable_comp hm).mp
    refine hi.mono (hm.comp_measurePreserving b.measure) (.of_forall fun x => ?_)
    simp only [Function.comp_apply, integrand, b.argument, b.character, norm_mul, ψ.norm_complex,
      mul_one, splitRead, ContinuousLinearMap.coe_coe, le_refl]
  obtain ⟨A, hp, ho⟩ := d.continues h ν
  have hs := (b.continuation ho hp d.height f).source (continuous_splitRead ι ℓ f) hi
  have he := hs.trans (b.pull f ℓ hh).2
  exact ⟨hh, he.symm.trans (at_origin d.δ Ω f)⟩

/-- Supply the source integral and the reflected continuation from entire families.
The scalar coordinate is preserved for use in the upper triangular law. -/
theorem SplitStep.of_entire {w : WeylLift P Q} [MeasurableSpace w.domain] {ξ : Measure w.domain}
    {V : Subgroup G} {χ' : V →* ℂˣ} {a' : JacquetCell V}
    {Ω' : ∀ x, Whittaker.functionals V χ' (Ind Q (w.act σ) x)}
    (r : SplitRoot ι w μ ξ) (b : SplitCell ι ψ μ a χ) (b' : SplitCell ι ψ μ a' χ')
    (d : SplitDirection ι P) (d' : SplitDirection ι Q)
    (h : EntireJacquet a χ σ ℓ.toLinearMap Ω)
    (h' : EntireJacquet a' χ' (w.act σ) ℓ.toLinearMap Ω')
    {m : ℕ} {η : Fˣ → ℂˣ} {s γ : ℂ} (hw : SplitWeight ι σ ν ℓ m η s)
    (hc : SplitFormula ψ μ m η s γ) :
    ∃ t : SplitStep ι w ξ ψ μ σ ν (Ω ν).val (Ω' (w.parameter ν)).val, t.ℓ = ℓ := by
  obtain ⟨A, hp, ho⟩ := d'.continues h' (w.parameter ν)
  have hi (f : P.normalizedInductionSmooth σ ν) :=
    d.integral b h f (hc _ (hw.upperLaw f) (continuous_splitRead ι ℓ f)).source
  exact ⟨⟨r, ℓ, U, V, χ, χ', a, a', b, b', hi, d'.δ, d'.height, _, A, hp, ho,
    at_origin d'.δ Ω'⟩, rfl⟩

theorem SplitRoot.coefficient {w : WeylLift P Q} [MeasurableSpace w.domain] {ξ : Measure w.domain}
    {V : Subgroup G} {χ' : V →* ℂˣ} {a' : JacquetCell V}
    {Ω' : ∀ x, Whittaker.functionals V χ' (Ind Q (w.act σ) x)}
    {J : w.Operator σ ν} (r : SplitRoot ι w μ ξ) (hJ : w.Realizes ξ J)
    (b : SplitCell ι ψ μ a χ) (b' : SplitCell ι ψ μ a' χ')
    (d : SplitDirection ι P) (d' : SplitDirection ι Q)
    (h : EntireJacquet a χ σ ℓ.toLinearMap Ω)
    (h' : EntireJacquet a' χ' (w.act σ) ℓ.toLinearMap Ω')
    {m : ℕ} {η : Fˣ → ℂˣ} {s γ : ℂ} (hw : SplitWeight ι σ ν ℓ m η s)
    (hc : SplitFormula ψ μ m η s γ) (f : P.normalizedInductionSmooth σ ν) :
    γ * (Ω' (w.parameter ν)).val (J f) = (Ω ν).val f := by
  obtain ⟨t, ht⟩ := SplitStep.of_entire r b b' d d' h h' hw hc
  exact t.coefficient hJ (by rw [ht]; exact hw) hc f

end SmoothModel
end Langlands.Endoscopy.GenericIntertwining
