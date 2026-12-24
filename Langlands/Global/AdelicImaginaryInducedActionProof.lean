import Langlands.Global.AdelicImaginaryInducedAction
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedRealizationProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroProof
import Langlands.Global.AdelicNormalizedConvolutionImaginarySpanProof
import Langlands.Global.AdelicNormalizedConvolutionHolomorphy
import Langlands.Global.AdelicTwistedConvolutionFibres
import Langlands.Global.AdelicSliceGrowthFamily
import Langlands.Global.AdelicShiftedEisensteinWavePacket
import Langlands.Analysis.L2BochnerRepresentative

/-! # The induced action at imaginary parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj InnerProductSpace ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi Langlands.Analysis

/-- Lift a strongly continuous family of pointwise isometries to square-integrable
functions. The index of the pointwise isometry may be a measurable function of the
base point. The fibre need not be separable. -/
theorem exists_continuous_pointwiseL2
    {A B Z E : Type*} [MeasurableSpace A] {μ₀ : Measure A}
    [TopologicalSpace B] [TopologicalSpace Z] [FirstCountableTopology Z]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {b : A → B} (hb : AEStronglyMeasurable b μ₀) (U : Z → B → E →ₗᵢ[ℂ] E)
    (hc : ∀ v, Continuous fun z : Z × B => U z.1 z.2 v) :
    ∃ T : Z → Lp E 2 μ₀ →ₗᵢ[ℂ] Lp E 2 μ₀,
      (∀ z f, ⇑(T z f) =ᵐ[μ₀] fun a => U z (b a) (f a)) ∧
      Continuous (fun w : Z × Lp E 2 μ₀ => T w.1 w.2) := by
  have h (z : Z) (f : Lp E 2 μ₀) : MemLp (fun a => U z (b a) (f a)) 2 μ₀ := by
    have cu : Continuous (fun w : B × E => U z w.1 w.2) :=
      continuous_prod_of_continuous_lipschitzWith' _ 1 (fun x => (U z x).isometry.lipschitzWith)
        (fun v => (hc v).comp (continuous_const.prodMk continuous_id))
    exact (Lp.memLp f).mono (cu.comp_aestronglyMeasurable
      (hb.prodMk (Lp.aestronglyMeasurable f))) (Filter.Eventually.of_forall fun _ =>
        (LinearIsometry.norm_map _ _).le)
  let t (z : Z) (f : Lp E 2 μ₀) := (h z f).toLp _
  have ht (z : Z) (f : Lp E 2 μ₀) : ⇑(t z f) =ᵐ[μ₀] fun a => U z (b a) (f a) :=
    (h z f).coeFn_toLp
  let T (z : Z) : Lp E 2 μ₀ →ₗᵢ[ℂ] Lp E 2 μ₀ := {
    toFun := t z
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [ht z (f+g), Lp.coeFn_add f g, Lp.coeFn_add (t z f) (t z g),
        ht z f, ht z g] with a h1 h2 h3 h4 h5
      simp only [h1, h2, h3, Pi.add_apply, map_add, h4, h5]
    map_smul' := by
      intro c f
      change t z (c • f) = c • t z f
      apply Lp.ext
      filter_upwards [ht z (c • f), Lp.coeFn_smul c f, Lp.coeFn_smul c (t z f),
        ht z f] with a h1 h2 h3 h4
      simp only [h1, h2, h3, Pi.smul_apply, map_smul, h4]
    norm_map' := by
      intro f
      have hn : ∀ᵐ a ∂μ₀, ‖t z f a‖ = ‖f a‖ := (ht z f).mono fun a ha => by
        rw [ha, LinearIsometry.norm_map]
      exact le_antisymm (Lp.norm_le_norm_of_ae_le (hn.mono fun _ e => e.le))
        (Lp.norm_le_norm_of_ae_le (hn.mono fun _ e => e.ge)) }
  refine ⟨T, ht, continuous_prod_of_continuous_lipschitzWith' _ 1
    (fun z => (T z).isometry.lipschitzWith) fun f => ?_⟩
  have ci : Continuous (fun z : Z × Z => ⟪T z.1 f, T z.2 f⟫_ℂ) := by
    let F (z : Z × Z) (a : A) := ⟪U z.1 (b a) (f a), U z.2 (b a) (f a)⟫_ℂ
    have he (z : Z × Z) : ⟪T z.1 f, T z.2 f⟫_ℂ = ∫ a, F z a ∂μ₀ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [ht z.1 f, ht z.2 f] with a h1 h2 using congrArg₂ (inner ℂ) h1 h2
    simp_rw [he]
    have hf : MemLp (⇑f) (↑(2 : ℕ)) μ₀ := by simpa using Lp.memLp f
    refine continuous_of_dominated (fun z => AEStronglyMeasurable.inner
      (h z.1 f).aestronglyMeasurable (h z.2 f).aestronglyMeasurable) ?_
      (hf.integrable_norm_pow (by decide)) (Filter.Eventually.of_forall fun a => ?_)
    · intro z
      filter_upwards with a
      simpa only [F, sq, LinearIsometry.norm_map] using
        norm_inner_le_norm (𝕜 := ℂ) (U z.1 (b a) (f a)) (U z.2 (b a) (f a))
    · exact ((hc (f a)).comp (continuous_fst.prodMk continuous_const)).inner
        ((hc (f a)).comp (continuous_snd.prodMk continuous_const))
  rw [continuous_iff_continuous_dist]
  have ce : Continuous (fun z : Z × Z => ‖T z.1 f - T z.2 f‖ ^ 2) := by
    simp_rw [norm_sub_sq (𝕜 := ℂ), LinearIsometry.norm_map]
    exact (continuous_const.sub (continuous_const.mul (Complex.continuous_re.comp ci))).add
      continuous_const
  simpa only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)] using ce.sqrt

namespace AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  {n : ℕ}

private theorem continuous_chart_heightPower (hK : IsIwasawaCompact p K)
    (e : (Fin n → ℝ) →ₗ[ℝ] RealCharacterParameter F P) :
    Continuous fun z : (Fin n → ℝ) × AdelicGroupPoints F G =>
      hK.heightPower (imaginaryParameter F P (e z.1)) z.2 := by
  classical
  let L := (imaginaryParameter F P).comp e
  let b (i : Fin n) : Fin n → ℝ := Pi.single i 1
  have expand (t : Fin n → ℝ) : t = ∑ i, t i • b i := by
    have hsingle (i : Fin n) : t i • b i = Pi.single i (t i) := by
      ext j
      by_cases h : j = i
      · subst j
        simp [b]
      · simp [b, Pi.single_eq_of_ne h]
    simp only [hsingle]
    ext j
    simp only [Finset.sum_apply, Finset.sum_pi_single, Finset.mem_univ, ite_true]
  have he (t : Fin n → ℝ) (x : AdelicGroupPoints F G) :
      complexParameterPairing F P (L t) (hK.height x) =
        ∑ i, t i • complexParameterPairing F P (L (b i)) (hK.height x) := by
    let M : (Fin n → ℝ) →ₗ[ℝ] ℂ :=
      ((LinearMap.applyₗ (R := ℝ) (M₂ := ℂ) (hK.height x)).comp
        ((complexParameterPairing F P).restrictScalars ℝ)).comp L
    change M t = ∑ i, t i • M (b i)
    conv_lhs => rw [expand t]
    simp only [map_sum, map_smul]
  have hsum : Continuous fun z : (Fin n → ℝ) × AdelicGroupPoints F G =>
      ∑ i, z.1 i • complexParameterPairing F P (L (b i)) (hK.height z.2) :=
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul
        ((continuous_complexParameterPairing_apply (L (b i))).comp
          (hK.continuous_height.comp continuous_snd))
  change Continuous (fun z : (Fin n → ℝ) × AdelicGroupPoints F G =>
    Complex.exp (complexParameterPairing F P (L z.1) (hK.height z.2)))
  rw [show (fun z : (Fin n → ℝ) × AdelicGroupPoints F G =>
    Complex.exp (complexParameterPairing F P (L z.1) (hK.height z.2))) =
    (fun z => Complex.exp (∑ i, z.1 i • complexParameterPairing F P (L (b i)) (hK.height z.2)))
    from funext fun z => congrArg Complex.exp (he z.1 z.2)]
  exact Complex.continuous_exp.comp hsum

omit [IsAffine G.X.left] [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left] in
private theorem norm_chart_heightPower (hK : IsIwasawaCompact p K)
    (ξ : RealCharacterParameter F P) (g : AdelicGroupPoints F G) :
    ‖hK.heightPower (imaginaryParameter F P ξ) g‖ = 1 := by
  rw [hK.norm_heightPower, EisensteinLine.parameterRealPart_imaginaryParameter']
  simp

end AdelicGroupPoints

namespace ImaginaryAction

open Langlands.TraceFormula.TwistedDiscrete Langlands.Endoscopy.RationalPullback

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M)

local notation "H" => AdelicGroupPoints F G
local notation "V" => Lp ℂ 2 X.measure
local notation "W" => inducedHilbertSpace D.K X.hK.isCompact D.rho D.hsmooth D.hcalc
  X.p X.iU X.l X.μM X.e X.β
local notation "res" => inducedRestriction D.K X.p X.l
local notation "Param" => RealCharacterParameter F X.P
local notation "im" => imaginaryParameter F X.P
local notation "Z" => (Fin X.n → ℝ) × H

private theorem right_section {ρ : Representation ℂ H X.Space} (hr : X.IsRightAction ρ)
    {h : X.Space} {v : H → ℂ} (hv : X.IsSection h v) (y : H) :
    X.IsSection (ρ y h) (fun g => v (g * y)) := by
  obtain ⟨R, hR⟩ := ((inducedRealization F G X).2.2 hr 1 continuous_const _ rfl
    (fun _ _ => rfl)).1
  obtain ⟨b, hb, he⟩ := (hR.graph h v).mpr hv
  apply (hR.graph _ _).mp
  refine ⟨⟨_, R.invariant y _ b.property⟩, ?_, ?_⟩
  · change characterTwist ρ 1 y b.val = _
    simp [characterTwist_apply, hb]
  · rw [R.equivariant]
    funext g
    change (R.eval b).val (g * y) = _
    simp [he]

private def phase (ν : Param) (y g : H) :=
  X.hK.heightPower (im ν) (g * y) / X.hK.heightPower (im ν) g

private theorem phase_left (ν : Param) (y : H) (a : AdelicGroupPoints F X.P) (g : H) :
    phase X ν y (AdelicGroupPoints.map F X.P G X.p a * g) = phase X ν y g :=
  X.hK.heightPower_ratio_map_mul (im ν) a g y

private theorem formula (ν : Param) (y : H) (v : H → ℂ) (g : H) :
    X.hK.parameterRightAction (im ν) y v g = phase X ν y g * v (g * y) := by
  rw [X.hK.parameterRightAction_apply, phase, div_mul_eq_mul_div, mul_comm]

private theorem parameter_section {k h : X.Space} {v : H → ℂ} (hv : X.IsSection h v)
    (ν : Param) (y : H) (hk : X.Represents k (X.hK.parameterRightAction (im ν) y v)) :
    X.IsSection k (X.hK.parameterRightAction (im ν) y v) := by
  refine ⟨?_, ?_, ?_, hk⟩
  · have hc := X.hK.continuous_heightPower (im ν)
    exact ((hv.1.comp (continuous_id.mul continuous_const)).mul
      (hc.comp (continuous_id.mul continuous_const))).div hc (X.hK.heightPower_ne_zero _)
  · intro a ha g
    obtain ⟨q, hq⟩ := parabolicQuotientSubgroup_le_range X.iU X.l ha
    rw [formula, formula, mul_assoc, hv.2.1 a ha]
    subst a
    exact congrArg (· * v (g * y)) (phase_left X ν y q g)
  · intro a ha g
    rw [formula, formula, mul_assoc, hv.2.2.1 a ha, phase_left, mul_left_comm]

private theorem phase_operator :
    ∃ T : Z → V →ₗᵢ[ℂ] V, (∀ (z : Z) (f : V), ⇑(T z f) =ᵐ[X.measure]
      fun a => phase X (X.e z.1) z.2 a.1 * f a) ∧
      Continuous (fun w : Z × V => T w.1 w.2) := by
  let U (z : Z) (k : H) : ℂ →ₗᵢ[ℂ] ℂ := {
    toFun := fun c => phase X (X.e z.1) z.2 k * c
    map_add' := fun _ _ => mul_add _ _ _
    map_smul' := fun _ _ => mul_left_comm _ _ _
    norm_map' := fun c => by simp [phase, norm_chart_heightPower] }
  refine exists_continuous_pointwiseL2 (b := fun a : D.K × RationalQuotient F M => (a.1 : H))
    (measurable_subtype_coe.comp measurable_fst).aestronglyMeasurable U (fun c => ?_)
  have hc := continuous_chart_heightPower X.hK X.e.toLinearMap
  have hk : Continuous (fun w : Z × H => w.2) := continuous_snd
  exact ((hc.comp (continuous_fst.fst.prodMk (hk.mul continuous_fst.snd))).div
    (hc.comp (continuous_fst.fst.prodMk hk))
    (fun _ => X.hK.heightPower_ne_zero _ _)).mul continuous_const

/-- The action before proving that the image remains in the closed span. -/
private theorem ambient :
    ∃ T : Param → H → X.Space →ₗᵢ[ℂ] V,
      (∀ h, Continuous (fun z : Z => T (X.e z.1) z.2 h)) ∧
      ∀ {h v}, X.IsSection h v → ∀ ν y, ⇑(T ν y h) =ᵐ[X.measure]
        res (X.hK.parameterRightAction (im ν) y v) := by
  obtain ⟨ρ, hr⟩ := (inducedRealization F G X).2.1
  obtain ⟨U, hu, hc⟩ := phase_operator X
  let R (y : H) : X.Space →ₗᵢ[ℂ] X.Space := ⟨ρ y, hr.norm y⟩
  let S (y : H) := (W).subtypeₗᵢ.comp (R y)
  let T (ν : Param) (y : H) := (U (X.e.symm ν, y)).comp (S y)
  refine ⟨T, fun h => ?_, fun {h v} hv ν y => ?_⟩
  · have c : Continuous (fun z : Z => S z.2 h) :=
      continuous_subtype_val.comp ((hr.continuous h).comp continuous_snd)
    change Continuous (fun z : Z => U (X.e.symm (X.e z.1), z.2) (S z.2 h))
    simp only [LinearEquiv.symm_apply_apply]
    exact hc.comp (continuous_id.prodMk c)
  · have hs : ⇑(S y h) =ᵐ[X.measure] res (fun g => v (g * y)) :=
      (right_section X hr hv y).2.2.2
    refine (hu (X.e.symm ν, y) (S y h)).trans ?_
    filter_upwards [hs] with a ha
    simp only [ha, inducedRestriction, formula, phase_left, LinearEquiv.apply_symm_apply]

local notation "dh" => (Measure.haar : Measure H)

private theorem translate_eq (ν : Param) (v : H → ℂ) (y : H) :
    X.hK.inducedRightTranslate (im ν) y v = X.hK.parameterRightAction (im ν) y v := by
  apply (X.hK.parameterTwistEquiv (im ν)).injective
  funext g
  exact (X.hK.parameterTwist_inducedRightTranslate (im ν) y v g).trans
    (X.hK.parameterTwist_parameterRightAction (im ν) y v g).symm

set_option maxHeartbeats 800000 in
private theorem ambient_average (ν : Param) {v φ : H → ℂ} (hv : X.IsForm v)
    (hc : Continuous φ) (hs : HasCompactSupport φ) (u : H → V) (cu : Continuous u)
    (hu : ∀ y, ⇑(u y) =ᵐ[X.measure] res (X.hK.parameterRightAction (im ν) y v)) :
    ⇑(∫ y, φ y • u y ∂dh) =ᵐ[X.measure] res (X.hK.inducedConvolution (im ν) φ v) := by
  let := LeftCosetSpace.isLocallyFiniteMeasure_discreteQuotientMeasure
    (rationalSubgroup F M) (isDiscrete_rationalSubgroup F M) X.μM
  have : SigmaFinite X.measure := by unfold InducingParabolic.measure inducedL2Measure; infer_instance
  let f (z : H × D.K) (m : AdelicGroupPoints F M) :=
    φ z.1 * (phase X ν z.1 z.2 * v (AdelicGroupPoints.map F X.P G X.p
      (AdelicGroupPoints.map F M X.P X.l m) * (z.2.val * z.1)))
  have cf : Continuous (fun z : (H × D.K) × AdelicGroupPoints F M => f z.1 z.2) := by
    have ck : Continuous (fun z : (H × D.K) × AdelicGroupPoints F M => z.1.2.val) :=
      continuous_subtype_val.comp continuous_fst.snd
    have cp := X.hK.continuous_heightPower (im ν)
    exact (hc.comp continuous_fst.fst).mul (((cp.comp (ck.mul continuous_fst.fst)).div
      (cp.comp ck) (fun _ => X.hK.heightPower_ne_zero _ _)).mul
      (hv.1.2.1.1.comp (((AdelicGroupPoints.map F X.P G X.p).continuous.comp
        ((AdelicGroupPoints.map F M X.P X.l).continuous.comp continuous_snd)).mul
        (ck.mul continuous_fst.fst))))
  have cm := LeftCosetSpace.continuous_out_of_invariant (rationalSubgroup F M) f cf
    (fun z _ hd m => congrArg (φ z.1 * ·) (congrArg (phase X ν z.1 z.2 * ·)
      (InducedInnerProductIntegrable.form_rational_mul hv.1.1 hd m (z.2.val * z.1))))
  let r (z : H × (D.K × RationalQuotient F M)) :=
    φ z.1 * res (X.hK.parameterRightAction (im ν) z.1 v) z.2
  have cr : Continuous r := by
    simpa only [Function.comp_def, r, f, inducedRestriction, formula, phase_left, mul_assoc] using
      cm.comp (show Continuous (fun z : H × (D.K × RationalQuotient F M) =>
        ((z.1, z.2.1), z.2.2)) by fun_prop)
  have hi : Integrable (fun y => φ y • u y) dh :=
    (hc.smul cu).integrable_of_hasCompactSupport (hs.smul_right (f' := u))
  unfold IsIwasawaCompact.inducedConvolution
  simp_rw [translate_eq]
  refine coeFn_integral_l2_ae_eq (f := r) hi cr.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun y =>
    (Lp.coeFn_smul _ _).trans ((hu y).const_smul (φ y))

/-- Left finite tests suffice to determine a continuous Hilbert-valued function. -/
theorem zero_of_averages {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (hK : IsCompact (D.K : Set H))
    (f : H → E) (hf : Continuous f)
    (ha : ∀ φ : H → ℂ, IsLeftFiniteTestFunction F G (D.K.comap (ofInfinite F G).toMonoidHom) φ →
      (∫ y, φ y • f y ∂dh) = 0) (g : H) : f g = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  refine eq_zero_of_forall_leftFiniteTestFunction hK
    (Φ := fun y => ⟪f y, f g⟫_ℂ) (hf.inner continuous_const) ?_ g
  intro φ hφ
  have hi : Integrable (fun y => φ y • f y) dh :=
    (hφ.1.smul hf).integrable_of_hasCompactSupport («μ» := dh)
      (hφ.2.1.smul_right (f' := f))
  calc
    _ = ∫ y, conj ⟪f g, φ y • f y⟫_ℂ ∂dh := by
      simp only [inner_conj_symm, inner_smul_left]
    _ = 0 := by
      rw [integral_conj, integral_inner hi, ha φ hφ, inner_zero_right, map_zero]

/-- The coefficients of a finite sum may be specialized at a single parameter. -/
theorem represents_sum {m : ℕ} {v : Fin m → H → ℂ} {x : Fin m → X.Space}
    (hv : ∀ i, X.Represents (x i) (v i)) (c : Fin m → ℂ) :
    X.Represents (∑ i, c i • x i) (fun g => ∑ i, c i * v i g) := by
  unfold InducingParabolic.Represents
  simp only [Submodule.coe_sum, Submodule.coe_smul]
  have terms : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ⇑(c i • (x i : V) : V) =ᵐ[X.measure] c i • res (v i) :=
    fun i _ => (Lp.coeFn_smul _ _).trans ((hv i).const_smul (c i))
  refine (Lp.coeFn_finsetSum _ _).trans ((eventuallyEq_sum terms).trans ?_)
  exact Filter.Eventually.of_forall fun g => by simp [inducedRestriction, Finset.sum_apply]

theorem finite_convolution {v φ : H → ℂ} (hv : X.IsForm v)
    (hφ : IsLeftFiniteTestFunction F G (D.K.comap (ofInfinite F G).toMonoidHom) φ) :
    ∃ (k : ℕ) (u : Fin k → H → ℂ) (b : Fin k → ComplexCharacterParameter F X.P → ℂ),
      (∀ i, X.IsForm (u i)) ∧ IsFiniteNormalizedConvolutionExpansion X.hK φ v u b :=
  normalizedConvolutionFiniteSpan_of_imaginarySpan normalizedConvolutionImaginarySpan
    F G X.P M X.U X.A X.p X.iU X.l X.a X.r X.hA X.hT X.π D.hG X.hUR X.hMul X.hπ
    D.K X.hK D.rho D.hsmooth D.hcalc D.hmax D.hrho X.μM X.hμM v hv φ hφ

private theorem translate_mem (ν : Param) {v : H → ℂ} (hv : X.IsForm v)
    (u : H → V) (cu : Continuous u)
    (hu : ∀ y, ⇑(u y) =ᵐ[X.measure] res (X.hK.parameterRightAction (im ν) y v)) (y : H) :
    u y ∈ W := by
  rw [← (W).orthogonal_orthogonal, Submodule.mem_orthogonal']
  intro w hw
  refine eq_zero_of_forall_leftFiniteTestFunction X.hK.isCompact
    (cu.inner (𝕜 := ℂ) (continuous_const (y := w))) ?_ y
  intro φ hφ
  have hi : Integrable (fun t => φ t • u t) dh :=
    (hφ.1.smul cu).integrable_of_hasCompactSupport (hφ.2.1.smul_right (f' := u))
  obtain ⟨k, a, b, ha, hb⟩ := finite_convolution X hv hφ
  choose x hx using fun i => (inducedRealization F G X).1 _ (ha i)
  have hs := represents_sum X (fun i => (hx i).2.2.2) (fun i => b i (im ν))
  have hr := ambient_average X ν hv hφ.1 hφ.2.1 u cu hu
  have he : X.hK.inducedConvolution (im ν) φ v = fun g => ∑ i, b i (im ν) * a i g :=
    funext (hb.2 _)
  rw [he] at hr
  have eq : (∫ t, φ t • u t ∂dh) = ((∑ i, b i (im ν) • x i : X.Space) : V) :=
    Lp.ext (hr.trans hs.symm)
  calc
    _ = ∫ t, conj ⟪w, φ t • u t⟫_ℂ ∂dh := by simp only [inner_conj_symm, inner_smul_left]
    _ = 0 := by
      rw [integral_conj, integral_inner hi, eq, inner_conj_symm]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.coe_mem _) hw

/-- Extensionality on represented forms, with unrestricted normed target. -/
theorem ext_on_forms {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T S : X.Space →L[ℂ] E}
    (h : ∀ v, X.IsForm v → ∀ x, X.Represents x v → T x = S x) : T = S := by
  have dense := Langlands.Analysis.Submodule.topologicalClosure_span_subtype_eq_top
    {f : V | ∃ v, X.IsForm v ∧ f =ᵐ[X.measure] res v}
  refine ContinuousLinearMap.ext_on (f := T) (g := S)
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr dense) ?_
  rintro x ⟨v, hv, hx⟩
  exact h v hv x hx

private theorem continuous_at_parameter {E : Type} [TopologicalSpace E] (u : Param → H → E)
    (hu : Continuous (fun z : Z => u (X.e z.1) z.2)) (ν : Param) : Continuous (u ν) := by
  simpa only [Function.comp_def, LinearEquiv.apply_symm_apply, id_eq] using
    hu.comp ((continuous_const (y := X.e.symm ν)).prodMk continuous_id)

private theorem restrict_ambient :
    ∃ T : Param → H → X.Space →ₗᵢ[ℂ] X.Space,
      (∀ h, Continuous (fun z : Z => T (X.e z.1) z.2 h)) ∧
      ∀ {h v}, X.IsSection h v → ∀ ν y, X.Represents (T ν y h)
        (X.hK.parameterRightAction (im ν) y v) := by
  obtain ⟨U, hc, hu⟩ := ambient X
  have hmem (ν : Param) (y : H) (h : X.Space) : U ν y h ∈ W := by
    have dense := Langlands.Analysis.Submodule.topologicalClosure_span_subtype_eq_top
      {f : V | ∃ v, X.IsForm v ∧ f =ᵐ[X.measure] res v}
    have hle : Submodule.span ℂ {x : X.Space | ∃ v, X.IsForm v ∧ X.Represents x v} ≤
        (W).comap (U ν y).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro x ⟨v, hv, hx⟩
      exact translate_mem X ν hv (fun t => U ν t x)
        (continuous_at_parameter X (fun ξ t => U ξ t x) (hc x) ν)
        (hu ⟨hv.1.2.1.1, hv.1.1, hv.2.1, hx⟩ ν) y
    have hcl : IsClosed (W : Set V) := Submodule.isClosed_topologicalClosure _
    apply (hcl.preimage (U ν y).continuous).closure_subset
    exact closure_mono (fun _ hx => hle hx)
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr dense h)
  let T (ν : Param) (y : H) : X.Space →ₗᵢ[ℂ] X.Space := {
    toLinearMap := LinearMap.codRestrict W (U ν y).toLinearMap (hmem ν y)
    norm_map' := (U ν y).norm_map }
  exact ⟨T, fun h => IsInducing.subtypeVal.continuous_iff.mpr (hc h), fun hv => hu hv⟩

private theorem same_vector {h k : X.Space} {v : H → ℂ} (hh : X.Represents h v)
    (hk : X.Represents k v) : h = k := Subtype.ext (Lp.ext (hh.trans hk.symm))

private theorem form_section {h : X.Space} {v : H → ℂ} (hv : X.IsForm v)
    (hh : X.Represents h v) : X.IsSection h v := ⟨hv.1.2.1.1, hv.1.1, hv.2.1, hh⟩

set_option maxHeartbeats 800000 in
private theorem exists_action : ∃ ρ, IsImaginaryInducedAction X ρ := by
  obtain ⟨T, hc, ht⟩ := restrict_ambient X
  have hone (ν : Param) : (T ν 1).toLinearMap = 1 := by
    have he : (T ν 1).toContinuousLinearMap = ContinuousLinearMap.id ℂ X.Space := by
      apply ext_on_forms X
      intro v hv h hh
      have hr := ht (form_section X hv hh) ν 1
      rw [map_one, Module.End.one_apply] at hr
      exact same_vector X hr hh
    exact congrArg ContinuousLinearMap.toLinearMap he
  have hmul (ν : Param) (y z : H) : (T ν (y * z)).toLinearMap =
      (T ν y).toLinearMap * (T ν z).toLinearMap := by
    have he : (T ν (y * z)).toContinuousLinearMap =
        (T ν y).toContinuousLinearMap.comp (T ν z).toContinuousLinearMap := by
      apply ext_on_forms X
      intro v hv h hh
      have hs := form_section X hv hh
      have hr := ht hs ν (y * z)
      rw [map_mul, Module.End.mul_apply] at hr
      exact same_vector X hr (ht (parameter_section X hs ν z (ht hs ν z)) ν y)
    exact congrArg ContinuousLinearMap.toLinearMap he
  let ρ (ν : Param) : Representation ℂ H X.Space := {
    toFun := fun y => (T ν y).toLinearMap
    map_one' := hone ν
    map_mul' := hmul ν }
  refine ⟨ρ, fun ν y h => (T ν y).norm_map h, hc,
    fun hv hh => ht (form_section X hv hh), ?_⟩
  intro v h hv hh ν φ hφ hs
  have ct := continuous_at_parameter X (fun ξ y => T ξ y h) (hc h) ν
  have hi : Integrable (fun y => φ y • T ν y h) dh :=
    (hφ.smul ct).integrable_of_hasCompactSupport (hs.smul_right (f' := fun y => T ν y h))
  let J : X.Space →L[ℂ] V := Submodule.subtypeL _
  change ⇑(J (∫ y, φ y • T ν y h ∂dh)) =ᵐ[X.measure] _
  rw [← J.integral_comp_comm hi]
  simp only [map_smul]
  exact ambient_average X ν hv hφ hs (fun y => J (T ν y h)) (J.continuous.comp ct)
    (ht (form_section X hv hh) ν)

private theorem origin {ρ : Param → Representation ℂ H X.Space} (hr : IsImaginaryInducedAction X ρ) :
    X.IsRightAction (ρ 0) ∧ ∀ σ, X.IsRightAction σ → ρ 0 = σ := by
  have h0 : X.IsRightAction (ρ 0) := by
    refine ⟨hr.norm 0, fun h => continuous_at_parameter X (fun ξ y => ρ ξ y h)
      (hr.continuous h) 0, ?_⟩
    intro v h hv hh y
    have he : X.hK.parameterRightAction (im 0) y v = fun g => v (g * y) := by
      funext g
      simp [IsIwasawaCompact.parameterRightAction_apply, IsIwasawaCompact.heightPower]
    rw [← he]
    exact hr.translate hv hh 0 y
  refine ⟨h0, fun σ hσ => ?_⟩
  apply MonoidHom.ext
  intro y
  let A : X.Space →ₗᵢ[ℂ] X.Space := ⟨ρ 0 y, h0.norm y⟩
  let B : X.Space →ₗᵢ[ℂ] X.Space := ⟨σ y, hσ.norm y⟩
  have he : A.toContinuousLinearMap = B.toContinuousLinearMap :=
    ext_on_forms X fun _ hv _ hh => same_vector X (h0.translate hv hh y) (hσ.translate hv hh y)
  exact congrArg ContinuousLinearMap.toLinearMap he

end ImaginaryAction

/-- The imaginary action is strongly continuous in both variables and specializes
at the origin to the unique right-translation action on the induced completion. -/
theorem imaginaryInducedAction : ImaginaryInducedActionStatement := by
  intro F _ _ G M _ _ _ _ _ D X
  exact ⟨ImaginaryAction.exists_action X, fun _ => ImaginaryAction.origin X⟩

end Langlands.Global
