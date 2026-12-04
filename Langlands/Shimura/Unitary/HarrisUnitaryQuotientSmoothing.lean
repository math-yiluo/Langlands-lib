import Langlands.Shimura.Unitary.HarrisUnitaryQuotientMeasure
import Langlands.Analysis.CompactManifoldIntegrableWeight
import Langlands.Representation.Unitary.IntegratedTranslationPointwiseProof
import Langlands.Analysis.Local.QuotientConvolutionKernelProof
import Langlands.Analysis.Local.QuotientNormalizingFunction

/-! # Smoothing square-integrable classes on the norm-one quotient -/

noncomputable section

open MeasureTheory Function Set
open scoped ContDiff Manifold Matrix.Norms.Operator NNReal ENNReal Pointwise Topology
  CompactlySupported

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

open Langlands.LinearLieGroup Langlands.QuotientIntegration

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "G¹" => HarrisUnitaryGroup n I d
local notation "𝔤₀" => HarrisUnitaryLieModel n I d
local notation "hU" => isExpLieAlgebra_of_isClosed G¹ (isClosed_harrisUnitaryGroup n I d)
local notation "IU" => 𝓘(ℝ, 𝔤₀)

local instance harrisUnitaryQuotientSmoothingLocallyCompactSpace :
    LocallyCompactSpace (HarrisUnitaryGroup n I d) := (hU).locallyCompactSpace
local instance harrisUnitaryQuotientSmoothingSecondCountableTopology :
    SecondCountableTopology (HarrisUnitaryGroup n I d) :=
  secondCountableTopology_subgroup _
local instance harrisUnitaryQuotientSmoothingGroupMeasurableSpace :
    MeasurableSpace (HarrisUnitaryGroup n I d) := borel _
local instance harrisUnitaryQuotientSmoothingGroupBorelSpace :
    BorelSpace (HarrisUnitaryGroup n I d) := ⟨rfl⟩

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "Q" => LeftQuotient Δ
local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ
local notation "q" => leftQuotientMap Δ

local instance harrisUnitaryQuotientSmoothingSubgroupMeasurableSpace : MeasurableSpace Δ := borel Δ
local instance harrisUnitaryQuotientSmoothingSubgroupBorelSpace : BorelSpace Δ := ⟨rfl⟩
local instance harrisUnitaryQuotientSmoothingQuotientMeasurableSpace :
    MeasurableSpace (LeftQuotient Δ) := borel _
local instance harrisUnitaryQuotientSmoothingQuotientBorelSpace :
    BorelSpace (LeftQuotient Δ) := ⟨rfl⟩

/-- Right convolution of a function on the quotient with a weight on the norm-one group:
`x ↦ ∫ φ(a) w(Δ x a) dμ(a)`. -/
def harrisUnitaryRightConvolution (μ : Measure G¹) (φ : G¹ → ℂ) (w : Q → ℂ) (x : G¹) : ℂ :=
  ∫ a, φ a * w (q (x * a)) ∂μ

omit [Fintype I] in
theorem harrisUnitaryRightConvolution_mul (μ : Measure G¹) (φ : G¹ → ℂ) (w : Q → ℂ) (γ : Δ)
    (x : G¹) :
    harrisUnitaryRightConvolution Δ μ φ w (γ.val * x) = harrisUnitaryRightConvolution Δ μ φ w x := by
  unfold harrisUnitaryRightConvolution
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  have h : q (γ.val * x * a) = q (x * a) := by
    change Quotient.mk _ (γ.val * x * a) = Quotient.mk _ (x * a)
    exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by simp [mul_assoc]))
  change φ a * w (q (γ.val * x * a)) = φ a * w (q (x * a))
  rw [h]

/-- The right convolution, as a function on the quotient. -/
def harrisUnitaryQuotientConvolution (μ : Measure G¹) (φ : G¹ → ℂ) (w : Q → ℂ) : Q → ℂ :=
  descend Δ (harrisUnitaryRightConvolution Δ μ φ w) (harrisUnitaryRightConvolution_mul Δ μ φ w)

omit [Fintype I] in
@[simp]
theorem harrisUnitaryQuotientConvolution_mk (μ : Measure G¹) (φ : G¹ → ℂ) (w : Q → ℂ)
    (x : G¹) :
    harrisUnitaryQuotientConvolution Δ μ φ w (q x) = ∫ a, φ a * w (q (x * a)) ∂μ :=
  rfl

variable [DiscreteTopology Δ]

local instance harrisUnitaryQuotientSmoothingCountIsHaarMeasure :
    (Measure.count : Measure Δ).IsHaarMeasure where
  lt_top_of_isCompact _ h := Measure.count_apply_lt_top.mpr h.finite_of_discrete
  open_pos _ _ h := Measure.count_ne_zero h

/-- For a compatible quotient measure, the projection to the quotient maps null sets back to
null sets: by Weil's formula the measure of `q⁻¹ s` is the integral over `s` of the number of
points in a fibre. -/
theorem harrisUnitary_quasiMeasurePreserving_mk (μ : Measure G¹) [μ.IsHaarMeasure]
    {ν : Measure Q} (hν : IsCompatible Δ μ Measure.count ν) :
    QuasiMeasurePreserving q μ ν := by
  have hΔ : IsClosed (Δ : Set G¹) := Subgroup.isClosed_of_discreteTopology (U := Δ)
  have hq : Measurable q := (leftQuotient_isOpenQuotientMap Δ).continuous.measurable
  refine ⟨hq, Measure.AbsolutelyContinuous.mk fun s hs hs0 => ?_⟩
  rw [Measure.map_apply hq hs, ← lintegral_indicator_one (hq hs),
    hν.lintegral_eq_lintegral_quotientAverageENNReal hΔ _ (measurable_one.indicator (hq hs))]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hs0] with z hz
  obtain ⟨g, rfl⟩ := Quotient.exists_rep z
  rw [quotientAverageENNReal_mk]
  have h0 : ∀ γ : Δ, (q ⁻¹' s).indicator (1 : G¹ → ℝ≥0∞) (γ.val * g) = 0 := by
    intro γ
    apply Set.indicator_of_notMem
    have he : q (γ.val * g) = Quotient.mk _ g :=
      Quotient.sound (QuotientGroup.rightRel_apply.2 (by simp))
    change q (γ.val * g) ∉ s
    rwa [he]
  simp only [h0, lintegral_zero]

/-- The pullback to the norm-one group of a square-integrable function on the quotient is
integrable on compact sets: integrate it against a continuous compactly supported weight equal
to one on the compact set (`quotientConvolutionKernel`). -/
theorem integrableOn_harrisUnitaryPullback (μ : Measure G¹) [μ.IsHaarMeasure] {ν : Measure Q}
    [IsFiniteMeasure ν]
    (hν : IsCompatible Δ μ Measure.count ν) (w : Lp ℂ 2 ν) {K : Set G¹} (hK : IsCompact K) :
    IntegrableOn (fun b => w (q b)) K μ := by
  have hΔ : IsClosed (Δ : Set G¹) := Subgroup.isClosed_of_discreteTopology (U := Δ)
  have : Countable Δ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  obtain ⟨b, hbK, -, hbc, -⟩ :=
    exists_continuous_one_zero_of_isCompact hK isClosed_empty (disjoint_empty K)
  let f : C_c(G¹, ℂ) := ⟨⟨fun x => (b x : ℂ), Complex.continuous_ofReal.comp b.continuous⟩,
    hbc.comp_left Complex.ofReal_zero⟩
  obtain ⟨_, _, hint, _⟩ := quotientConvolutionKernel Δ hΔ Measure.count μ ν hν f
  refine ((hint 1 w).1).integrableOn.congr_fun (fun x hx => ?_) hK.isClosed.measurableSet
  change (b x : ℂ) * w (q (1 * x)) = w (q x)
  simp [hbK hx]

/-- The right convolution only depends on the class of a function modulo null sets of a
compatible quotient measure. -/
theorem harrisUnitaryRightConvolution_congr (μ : Measure G¹) [μ.IsHaarMeasure]
    {ν : Measure Q} (hν : IsCompatible Δ μ Measure.count ν)
    (φ : G¹ → ℂ) {w u : Q → ℂ} (h : w =ᵐ[ν] u) :
    harrisUnitaryRightConvolution Δ μ φ w = harrisUnitaryRightConvolution Δ μ φ u := by
  funext x
  have h1 : w ∘ q =ᵐ[μ] u ∘ q := (harrisUnitary_quasiMeasurePreserving_mk Δ μ hν).ae_eq_comp h
  have h2 : (w ∘ q) ∘ (x * ·) =ᵐ[μ] (u ∘ q) ∘ (x * ·) :=
    (measurePreserving_mul_left μ x).quasiMeasurePreserving.ae_eq_comp h1
  exact integral_congr_ae (h2.mono fun a ha => congrArg (φ a * ·) ha)

/-- The descended right convolution only depends on the class of a function modulo null sets of
a compatible quotient measure. -/
theorem harrisUnitaryQuotientConvolution_congr (μ : Measure G¹) [μ.IsHaarMeasure]
    {ν : Measure Q} (hν : IsCompatible Δ μ Measure.count ν) (φ : G¹ → ℂ) {w u : Q → ℂ}
    (h : w =ᵐ[ν] u) :
    harrisUnitaryQuotientConvolution Δ μ φ w = harrisUnitaryQuotientConvolution Δ μ φ u := by
  funext z
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  exact congrFun (harrisUnitaryRightConvolution_congr Δ μ hν φ h) x

/-- **Smoothing**: the right convolution of a square-integrable function on the quotient with a
smooth compactly supported weight is a smooth function on the norm-one group. Near `x₀ exp 0`
it is `Y ↦ ∫_C w(Δ b) φ(exp(Y)⁻¹ x₀⁻¹ b) db` over a fixed compact set `C`, which is smooth by
differentiation under the integral sign (`compactManifoldIntegrableWeight`). -/
theorem contMDiff_harrisUnitaryRightConvolution (μ : Measure G¹) [μ.IsHaarMeasure]
    {ν : Measure Q} [IsFiniteMeasure ν]
    (hν : IsCompatible Δ μ Measure.count ν) {φ : G¹ → ℂ}
    (hφ : letI := (hU).chartedSpace; ContMDiff IU 𝓘(ℝ, ℂ) ∞ φ) (hφc : HasCompactSupport φ)
    (w : Lp ℂ 2 ν) :
    letI := (hU).chartedSpace;
      ContMDiff IU 𝓘(ℝ, ℂ) ∞ (harrisUnitaryRightConvolution Δ μ φ w) := by
  let h := hU
  let _ := h.chartedSpace
  have := h.lieGroup ∞
  intro x₀
  rw [h.contMDiffAt_iff_expG]
  let C : Set G¹ :=
    (fun p : 𝔤₀ × G¹ => x₀ * h.expG p.1 * p.2) '' (Metric.closedBall 0 1 ×ˢ tsupport φ)
  have hC : IsCompact C :=
    ((isCompact_closedBall _ _).prod hφc).image
      ((continuous_const.mul (h.continuous_expG.comp continuous_fst)).mul continuous_snd)
  have hCm : MeasurableSet C := hC.isClosed.measurableSet
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let a : C → ℂ := fun b => w (q b.val)
  have ha : Measurable a :=
    ((Lp.stronglyMeasurable w).measurable.comp
      (leftQuotient_isOpenQuotientMap Δ).continuous.measurable).comp measurable_subtype_coe
  have hai : Integrable a (μ.comap Subtype.val) :=
    (integrableOn_iff_comap_subtypeVal hCm).1 (integrableOn_harrisUnitaryPullback Δ μ hν w hC)
  let j : C(C, G¹) := ⟨Subtype.val, continuous_subtype_val⟩
  let kern : 𝔤₀ × G¹ → ℂ := fun p => φ ((h.expG p.1)⁻¹ * (x₀⁻¹ * p.2))
  have hkern : ContMDiff (ModelWithCorners.prod IU IU) 𝓘(ℝ, ℂ) ∞ kern :=
    hφ.comp ((h.contMDiff_expG.comp contMDiff_fst).inv (I := IU)
      |>.mul (contMDiff_const.mul contMDiff_snd))
  obtain ⟨-, hsmooth, -⟩ := Langlands.Analysis.compactManifoldIntegrableWeight C 𝔤₀ 𝔤₀ 𝔤₀ G¹ ℂ
    (μ.comap Subtype.val) a ha hai j kern hkern
  have hcd := contMDiff_iff_contDiff.1 hsmooth
  have hK : ∀ g : G¹, harrisUnitaryRightConvolution Δ μ φ w g =
      ∫ b, φ (g⁻¹ * b) * w (q b) ∂μ := by
    intro g
    have := integral_mul_left_eq_self (μ := μ) (fun b => φ (g⁻¹ * b) * w (q b)) g
    simp only [inv_mul_cancel_left] at this
    exact this
  have hvan : ∀ Y ∈ Metric.closedBall (0 : 𝔤₀) 1, ∀ b, b ∉ C →
      φ ((x₀ * h.expG Y)⁻¹ * b) = 0 := by
    intro Y hY b hb
    by_contra hne
    apply hb
    refine ⟨(Y, (x₀ * h.expG Y)⁻¹ * b), ⟨hY, subset_tsupport _ hne⟩, ?_⟩
    show x₀ * h.expG Y * ((x₀ * h.expG Y)⁻¹ * b) = b
    exact mul_inv_cancel_left _ _
  refine hcd.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : 𝔤₀) one_pos] with Y hY
  rw [hK, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := C)
    (fun b hb => by rw [hvan Y hY b hb, zero_mul]), ← integral_subtype_comap hCm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  show φ ((x₀ * h.expG Y)⁻¹ * b.val) * w (q b.val) =
    w (q b.val) • φ ((h.expG Y)⁻¹ * (x₀⁻¹ * b.val))
  rw [smul_eq_mul, mul_comm (φ _), mul_inv_rev, mul_assoc]

/-- The right convolution of a square-integrable function with a smooth compactly supported
weight descends to a smooth function on the quotient. -/
theorem harrisUnitaryQuotientConvolution_mem (μ : Measure G¹) [μ.IsHaarMeasure]
    {ν : Measure Q} [IsFiniteMeasure ν]
    (hν : IsCompatible Δ μ Measure.count ν) {φ : G¹ → ℂ}
    (hφ : letI := (hU).chartedSpace; ContMDiff IU 𝓘(ℝ, ℂ) ∞ φ) (hφc : HasCompactSupport φ)
    (w : Lp ℂ 2 ν) :
    harrisUnitaryQuotientConvolution Δ μ φ w ∈ S∞ :=
  (mem_harrisUnitarySmoothQuotient_iff Δ _).2
    (contMDiff_harrisUnitaryRightConvolution Δ μ hν hφ hφc w)

/-- In a square-integrable realization, the Bochner integral `∫ φ(g) R(g) w dμ(g)` of the right
regular representation is represented by the pointwise right convolution
(`integratedTranslationPointwise`). -/
theorem harrisUnitaryQuotientL2_integral_ae_eq [CompactSpace Q] (μ : Measure G¹)
    [μ.IsHaarMeasure]
    (L : HarrisUnitaryQuotientL2 n I d Δ) {φ : G¹ → ℂ} (hφ : Integrable φ μ)
    (w : Lp ℂ 2 L.measure) :
    Integrable (fun g => φ g • L.rightAction g w) μ ∧
      ((∫ g, φ g • L.rightAction g w ∂μ : Lp ℂ 2 L.measure) : Q → ℂ) =ᵐ[L.measure]
        harrisUnitaryQuotientConvolution Δ μ φ w := by
  have := L.finite
  let act : Q → G¹ → Q := fun z g => rightTranslate Δ g z
  have hact : Continuous (fun p : Q × G¹ => act p.1 p.2) := by
    have he : (fun p : Q × G¹ => act p.1 p.2) = fun p => MulOpposite.op p.2 • p.1 := by
      funext p
      obtain ⟨z, g⟩ := p
      induction z using Quotient.inductionOn with
      | h x => rfl
    rw [he]
    exact continuous_smul.comp
      ((MulOpposite.continuous_op.comp continuous_snd).prodMk continuous_fst)
  have hnorm : ∀ (g : G¹) (f : Lp ℂ 2 L.measure), ‖L.rightAction g f‖ = ‖f‖ := fun g =>
    (LinearMap.norm_map_iff_inner_map_map (L.rightAction g).toLinearMap).mpr
      (L.inner_preserving g)
  have hmeas : ∀ f : Lp ℂ 2 L.measure,
      AEStronglyMeasurable (fun g => L.rightAction g f) μ := fun f =>
    (L.orbit_continuous f).aestronglyMeasurable
  have hp := Langlands.Analysis.integratedTranslationPointwise Q L.measure G¹ μ act
    hact.measurable (harrisUnitaryQuotientL2_measurePreserving Δ L) L.rightAction hnorm hmeas
    L.rightAction_apply φ hφ w
  refine ⟨Langlands.Analysis.isometricActionIntegrand_integrable μ L.rightAction hnorm hmeas φ
    hφ w, ?_⟩
  have heq : ((∫ g, φ g • L.rightAction g w ∂μ : Lp ℂ 2 L.measure) : Q → ℂ) =
      (Langlands.Analysis.integratedIsometricAction μ L.rightAction hnorm hmeas φ hφ w :
        Q → ℂ) := rfl
  rw [heq]
  refine hp.2.trans (Filter.Eventually.of_forall fun z => ?_)
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  rfl

/-- **Gårding smoothing in a square-integrable realization**: for every Haar measure `μ` on the
norm-one group, every smooth compactly supported `φ` and every class `u`, the vector
`∫ φ(g) R(g) u dμ(g)` is the class of a smooth function on the quotient. -/
theorem exists_harrisUnitaryQuotientL2_integral_eq [CompactSpace Q]
    (L : HarrisUnitaryQuotientL2 n I d Δ) (μ : Measure G¹) [μ.IsHaarMeasure] {φ : G¹ → ℂ}
    (hφ : letI := (hU).chartedSpace; ContMDiff IU 𝓘(ℝ, ℂ) ∞ φ) (hφc : HasCompactSupport φ)
    (u : Lp ℂ 2 L.measure) :
    ∃ h : S∞, ∫ g, φ g • L.rightAction g u ∂μ = L.smoothEmbedding h := by
  let _ := (hU).chartedSpace
  obtain ⟨c, hc, hν⟩ := exists_harrisUnitaryQuotientL2_isCompatible Δ L
  let μ₀ : Measure G¹ := c • Measure.haar
  have : μ₀.IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul _ hc
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, μ = r • μ₀ := ⟨_, Measure.isMulLeftInvariant_eq_smul μ μ₀⟩
  have := L.finite
  have hφi : Integrable φ μ₀ := hφ.continuous.integrable_of_hasCompactSupport hφc
  let h : S∞ := ⟨harrisUnitaryQuotientConvolution Δ μ₀ φ u,
    harrisUnitaryQuotientConvolution_mem Δ μ₀ hν hφ hφc u⟩
  have hX : ∫ g, φ g • L.rightAction g u ∂μ₀ = L.smoothEmbedding h :=
    Lp.ext ((harrisUnitaryQuotientL2_integral_ae_eq Δ μ₀ L hφi u).2.trans
      (L.smoothEmbedding_apply h).symm)
  refine ⟨((r : ℝ) : ℂ) • h, ?_⟩
  subst hr
  rw [integral_smul_nnreal_measure, hX, map_smul, NNReal.smul_def,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

end Langlands.Shimura
