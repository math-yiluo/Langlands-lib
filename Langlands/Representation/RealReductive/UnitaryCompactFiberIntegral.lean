import Langlands.Representation.RealReductive.UnitaryCompactDescent

/-! # Angles near a unitary torus point with compact centralizer -/

open Filter Function Langlands.QuotientIntegration Langlands.TraceFormula
open MeasureTheory MeasureTheory.Measure Set Topology
open scoped ContDiff Matrix.Norms.Elementwise

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n
local notation "Z" γ:max => (pointCentralizer ι n p γ)
local notation "R" z:max γ:max => (Subgroup.subgroupOf (Z γ) (Z z))

private def circleSpectrum (θ : Angles) (i : ι) (k : Fin n) : ℂ :=
  circlePoint (θ (i, k))

private theorem contDiff_circleSpectrum (i : ι) (k : Fin n) :
    ContDiff ℝ ∞ (fun θ : Angles => circleSpectrum θ i k) := by
  have h := contDiff_apply (n := ∞) ℝ (fun _ : ι × Fin n => ℝ) (i, k)
  simpa only [circleSpectrum, circlePoint, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Function.comp_def, Complex.real_smul, mul_one] using
    ((Real.contDiff_cos.comp h).smul_const (1 : ℂ)).add
      ((Real.contDiff_sin.comp h).smul_const Complex.I)

private theorem continuous_circleSpectrum : Continuous (circleSpectrum (ι := ι) (n := n)) :=
  continuous_pi fun i => continuous_pi fun k => (contDiff_circleSpectrum i k).continuous

/-- In a sufficiently small closed ball of angles, distinct reference eigenvalues
in a given factor stay distinct. -/
theorem exists_closedBall_separated_unitaryAngles (θ₀ : Angles) :
    ∃ r : ℝ, 0 < r ∧ ∀ θ ∈ Metric.closedBall θ₀ r, ∀ i k l,
      circlePoint (θ₀ (i, k)) ≠ circlePoint (θ₀ (i, l)) →
      circlePoint (θ (i, k)) ≠ circlePoint (θ (i, l)) := by
  let U := ⋂ (i : ι) (k : Fin n) (l : Fin n), {θ : Angles |
    circleSpectrum θ₀ i k ≠ circleSpectrum θ₀ i l → circleSpectrum θ i k ≠ circleSpectrum θ i l}
  have hU : IsOpen U := by
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
      isOpen_iInter_of_finite fun l => ?_
    by_cases h : circleSpectrum θ₀ i k = circleSpectrum θ₀ i l
    · simp [h]
    · have hset : {θ : Angles | circleSpectrum θ₀ i k ≠ circleSpectrum θ₀ i l →
          circleSpectrum θ i k ≠ circleSpectrum θ i l} =
          {θ : Angles | circleSpectrum θ i k ≠ circleSpectrum θ i l} := by
        ext θ
        exact ⟨fun hθ => hθ h, fun hθ _ => hθ⟩
      rw [hset]
      exact isOpen_ne_fun (contDiff_circleSpectrum i k).continuous
        (contDiff_circleSpectrum i l).continuous
  have hθ₀ : θ₀ ∈ U := by simp [U]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hθ₀)
  refine ⟨r / 2, half_pos hr, fun θ hθ => ?_⟩
  have hdist : dist θ θ₀ < r := (Metric.mem_closedBall.mp hθ).trans_lt (half_lt_self hr)
  simpa only [U, mem_iInter, mem_ofPred_eq, circleSpectrum] using hball (Metric.mem_ball.mpr hdist)

variable [DecidableEq ι]

/-- Apply a fixed test function after conjugation by the reference centralizer
and integrate over that centralizer. -/
def unitaryCentralizerAngleIntegral (z : G) (η : Measure (Z z)) (W : G → ℂ)
    (θ : Angles) : ℂ :=
  ∫ h : Z z, W (h.val⁻¹ * torusPoint ι n p θ * h.val) ∂η

omit [DecidableEq ι] in
private theorem contDiff_unitaryCentralizerAngleIntegral {z : G} [CompactSpace (Z z)]
    {η : Measure (Z z)} [IsFiniteMeasureOnCompacts η] {W : G → ℂ}
    (hW : IsTestFunction ι n p W) :
    ContDiff ℝ ∞ (unitaryCentralizerAngleIntegral z η W) := by
  obtain ⟨_, F, hF, hWF⟩ := hW
  let L (h : Z z) : A →L[ℝ] A :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Y => unitaryMatrices ι n p h.val⁻¹ * Y * unitaryMatrices ι n p h.val
        map_add' := fun X Y => by rw [mul_add, add_mul]
        map_smul' := fun a X => by simp }
  have hmat : Continuous (unitaryMatrices ι n p) := isClosedEmbedding_unitaryMatrices.continuous
  have hval := hmat.comp (continuous_subtype_val : Continuous ((↑) : Z z → G))
  have hinv := (hmat.comp continuous_inv).comp (continuous_subtype_val : Continuous ((↑) : Z z → G))
  have hL : Continuous L := by
    apply continuous_clm_apply.mpr
    intro Y
    exact (hinv.mul continuous_const).mul hval
  have h := (Langlands.Analysis.compactLinearParameterIntegral (Z z) A A η
    univ isCompact_univ univ isOpen_univ univ isOpen_univ (fun _ => 1) continuous_const
    L hL F hF.contDiffOn (fun _ _ _ _ => mem_univ _)).1
  have hI := contDiffOn_univ.mp h
  simp only [setIntegral_univ, one_mul] at hI
  have hA : ContDiff ℝ ∞ (angleMatrices ι n) := by
    refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun k => contDiff_pi.mpr fun l => ?_
    by_cases hkl : k = l
    · subst l
      simpa only [angleMatrices, Matrix.diagonal_apply_eq, circleSpectrum] using
        contDiff_circleSpectrum i k
    · simp only [angleMatrices, Matrix.diagonal_apply_ne _ hkl]
      exact contDiff_const
  convert hI.comp hA using 1
  funext θ
  apply integral_congr_ae (Eventually.of_forall fun h => ?_)
  exact hWF _

omit [DecidableEq ι] in
private theorem unitaryCentralizerAngleIntegral_eq_relative {z : G} [CompactSpace (Z z)]
    {μ : Measure (Z z)} {θ : Angles} {W : G → ℂ} (hW : IsTestFunction ι n p W)
    (η : @Measure (R z (torusPoint ι n p θ)) (borel _))
    (ν : @Measure (LeftQuotient (R z (torusPoint ι n p θ))) (borel _))
    (hr : letI : MeasurableSpace (R z (torusPoint ι n p θ)) := borel _
      IsMulRightInvariant η)
    (hc : letI : MeasurableSpace (R z (torusPoint ι n p θ)) := borel _
      letI : BorelSpace (R z (torusPoint ι n p θ)) := ⟨rfl⟩
      letI : MeasurableSpace (LeftQuotient (R z (torusPoint ι n p θ))) := borel _
      letI : BorelSpace (LeftQuotient (R z (torusPoint ι n p θ))) := ⟨rfl⟩
      letI := hr
      IsCompatible (R z (torusPoint ι n p θ)) μ η ν) :
    unitaryCentralizerAngleIntegral z μ W θ =
      ((η univ).toReal : ℂ) * ∫ q, relativeUnitaryOrbitalFunction z (torusPoint ι n p θ) W q ∂ν := by
  let γ := torusPoint ι n p θ
  let : MeasurableSpace (R z γ) := borel _
  let : BorelSpace (R z γ) := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient (R z γ)) := borel _
  let : BorelSpace (LeftQuotient (R z γ)) := ⟨rfl⟩
  have : IsMulRightInvariant η := hr
  let φ (h : Z z) := W (h.val⁻¹ * γ * h.val)
  obtain ⟨_, F, hF, hWF⟩ := hW
  have hWc : Continuous W := by
    rw [show W = F ∘ unitaryMatrices ι n p from funext hWF]
    exact hF.continuous.comp isClosedEmbedding_unitaryMatrices.continuous
  have hv : Continuous ((↑) : Z z → G) := continuous_subtype_val
  have hφ : Continuous φ := hWc.comp ((hv.inv.mul continuous_const).mul hv)
  have havg : quotientAverage (R z γ) η φ =
      fun q => ((η univ).toReal : ℂ) * relativeUnitaryOrbitalFunction z γ W q := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      change (∫ k : R z γ, φ (k.val * g) ∂η) =
        ((η univ).toReal : ℂ) * relativeUnitaryOrbitalFunction z γ W (leftQuotientMap (R z γ) g)
      simp only [relativeUnitaryOrbitalFunction, Function.comp_apply, relativeLeftQuotientMap_mk,
        mul_one]
      have hleft (k : R z γ) : φ (k.val * g) = φ g := by
        let k' : Z γ := ⟨k.val.val, k.property⟩
        exact congrArg W (twistedConj_left_mul (MonoidHom.id G) γ k' g.val)
      simp_rw [hleft]
      rw [integral_const]
      exact Algebra.smul_def _ _
  change (∫ h, φ h ∂μ) = _
  rw [← hc.integral_formula φ hφ (HasCompactSupport.of_compactSpace φ), havg, integral_const_mul]

/-- Near a torus point with compact centralizer, the orbital integral multiplied
by the centralizer mass agrees with one smooth function of the angles. -/
theorem exists_smooth_mass_mul_unitaryOrbital {μ : Measure G} [IsHaarMeasure μ]
    {θ₀ : Angles} [CompactSpace (Z (torusPoint ι n p θ₀))]
    {c₀ : ℝ} (Mz : OrbitMeasures ι n p μ (torusPoint ι n p θ₀) c₀)
    {f : G → ℂ} (hf : IsTestFunction ι n p f) :
    ∃ F : Angles → ℂ, ContDiff ℝ ∞ F ∧
      F θ₀ = ((Mz.centralizer univ).toReal : ℂ) *
        orbitalIntegral (torusPoint ι n p θ₀) Mz.quotient f ∧
      ∀ᶠ θ in 𝓝 θ₀, ∀ (c : ℝ) (M : OrbitMeasures ι n p μ (torusPoint ι n p θ) c),
        F θ = ((M.centralizer univ).toReal : ℂ) *
          orbitalIntegral (torusPoint ι n p θ) M.quotient f := by
  obtain ⟨r, hr, hsep⟩ := exists_closedBall_separated_unitaryAngles θ₀
  let z := torusPoint ι n p θ₀
  let T := circleSpectrum '' Metric.closedBall θ₀ r
  have hT : IsCompact T := (isCompact_closedBall _ _).image continuous_circleSpectrum
  have hzT : circleSpectrum θ₀ ∈ T := mem_image_of_mem _ (Metric.mem_closedBall_self hr.le)
  have hTsep : ∀ d ∈ T, ∀ i k l, circleSpectrum θ₀ i k ≠ circleSpectrum θ₀ i l → d i k ≠ d i l := by
    rintro _ ⟨θ, hθ, rfl⟩
    exact hsep θ hθ
  have hdiag (θ : Angles) (i : ι) :
      unitaryMatrices ι n p (torusPoint ι n p θ) i = Matrix.diagonal (circleSpectrum θ i) := rfl
  obtain ⟨b, _, hW, hWz, hWnear⟩ := exists_unitaryCompactDescent (hdiag θ₀) hT hzT hTsep Mz hf
  let W := unitaryCompactConjugationAverage μ b f
  let F := unitaryCentralizerAngleIntegral z Mz.centralizer W
  have : IsHaarMeasure Mz.centralizer := Mz.haar
  refine ⟨F, contDiff_unitaryCentralizerAngleIntegral hW, ?_, ?_⟩
  · have hfixed (h : Z z) : h.val⁻¹ * z * h.val = z := by
      simpa only [MonoidHom.id_apply, mul_one, inv_one, one_mul] using
        twistedConj_left_mul (MonoidHom.id G) z h (1 : G)
    simp only [F, unitaryCentralizerAngleIntegral, ← show z = torusPoint ι n p θ₀ from rfl, hfixed,
      integral_const, Algebra.smul_def]
    exact congrArg (((Mz.centralizer univ).toReal : ℂ) * ·) hWz
  · filter_upwards [Metric.closedBall_mem_nhds θ₀ hr] with θ hθ
    intro c M
    obtain ⟨hle, η, ν, _, hrη, hmap, hc, hO⟩ :=
      hWnear (circleSpectrum θ) (mem_image_of_mem _ hθ) _ (hdiag θ) c M
    let γ := torusPoint ι n p θ
    let : MeasurableSpace (R z γ) := borel _
    let : BorelSpace (R z γ) := ⟨rfl⟩
    have hmass : η univ = M.centralizer univ := by
      have he : Measurable (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hle) :=
        (HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv hle).continuous.measurable
      rw [← hmap, Measure.map_apply he MeasurableSet.univ, preimage_univ]
    rw [show F θ = _ from unitaryCentralizerAngleIntegral_eq_relative hW η ν hrη hc, hmass, ← hO]

end

end Langlands.RealReductive
