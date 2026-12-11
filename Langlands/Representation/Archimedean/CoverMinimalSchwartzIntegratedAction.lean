import Langlands.Representation.Archimedean.CoverMinimalContinuousAction
import Langlands.Representation.Archimedean.CoverSchwartzLeftTranslation
import Langlands.Representation.Archimedean.CoverSplitCoordinateGrowth

/-! # Integrated Schwartz action on the minimal compact picture -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Function Langlands.Archimedean MeasureTheory Filter Set

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "scale" => coverAlgebraicScale R p
local notation "π" => P.coverMinimalCompactAction p hp hP

include hp hP in
/-- The split character is bounded by a fixed power of the algebraic scale
uniformly on compact parameter sets. -/
theorem exists_norm_coverMinimalSplitWeight_le {Q : Set P.ComplexDual} (hQ : IsCompact Q) :
    ∃ C ≥ (1 : ℝ), ∃ m : ℕ, ∀ ν ∈ Q, ∀ g : E,
      ‖P.coverMinimalSplitWeight p hp hP ν g‖ ≤ C * scale g ^ m := by
  let ℓ (ν : P.ComplexDual) :=
    -P.complexDualToRealCLM (ν + ComplexDual.ofReal (P := P) P.rho)
  have hℓ : Continuous ℓ :=
    (P.continuous_complexDualToRealCLM.comp (continuous_id.add continuous_const)).neg
  have hnorm : Continuous (fun l : P.splitPart →L[ℝ] ℂ => ‖l‖) :=
    @continuous_norm (P.splitPart →L[ℝ] ℂ) _
  obtain ⟨L, hL⟩ := hQ.bddAbove_image (hnorm.comp hℓ).continuousOn
  obtain ⟨B, hB, C, hC, hsplit⟩ := P.exists_exp_norm_coverSplitCoordinate_le p hp hP
  obtain ⟨m, hm⟩ := exists_nat_ge (B * L)
  refine ⟨C ^ m, one_le_pow₀ hC, m, fun ν hν g => ?_⟩
  let X := P.coverSplitCoordinate p hp hP g
  change ‖Complex.exp (ℓ ν X)‖ ≤ C ^ m * scale g ^ m
  rw [Complex.norm_exp, ← mul_pow]
  calc
    Real.exp (ℓ ν X).re ≤ Real.exp ((m : ℝ) * (‖X‖ / B)) := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ ‖ℓ ν X‖ := Complex.re_le_norm _
        _ ≤ ‖ℓ ν‖ * ‖X‖ := (ℓ ν).le_opNorm X
        _ ≤ L * ‖X‖ := mul_le_mul_of_nonneg_right (hL ⟨ν, hν, rfl⟩) (norm_nonneg _)
        _ = (B * L) * (‖X‖ / B) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hm (div_nonneg (norm_nonneg _) hB.le)
    _ = Real.exp (‖X‖ / B) ^ m := Real.exp_nat_mul _ _
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (hsplit g) m

variable [CompactSpace (R.coverMaximalCompact p)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

include hp hP in
/-- Uniform polynomial growth of the action on the continuous compact model. -/
theorem exists_norm_coverMinimalCompactAction_le {Q : Set P.ComplexDual} (hQ : IsCompact Q) :
    ∃ C ≥ (1 : ℝ), ∃ m : ℕ, ∀ ν ∈ Q, ∀ (g : E) (v : C(K, V)),
      ‖π ν g v‖ ≤ C * scale g ^ m * ‖v‖ := by
  obtain ⟨C, hC, m, hw⟩ := P.exists_norm_coverMinimalSplitWeight_le p hp hP hQ
  have hK : IsCompact (K : Set E) :=
    hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    (R.continuous_coverAlgebraicScale p hp).continuousOn
  let T := max 1 D
  have hT : 1 ≤ T := le_max_left _ _
  refine ⟨C * T ^ m, one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hT), m,
    fun ν hν g v => ?_⟩
  have hg : 0 ≤ scale g := zero_le_one.trans (one_le_coverAlgebraicScale R p g)
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro k
  have hk : scale (k : E) ≤ T :=
    (le_abs_self _).trans ((hD k k.property).trans (le_max_right _ _))
  have hscale : scale (g⁻¹ * (k : E)) ≤ T * scale g := by
    calc
      _ ≤ scale g⁻¹ * scale (k : E) := coverAlgebraicScale_mul_le R p _ _
      _ ≤ _ := by
        rw [coverAlgebraicScale_inv, mul_comm T]
        exact mul_le_mul_of_nonneg_left hk hg
  rw [coverMinimalCompactAction_apply, norm_smul]
  have hnon : 0 ≤ scale (g⁻¹ * (k : E)) :=
    zero_le_one.trans (one_le_coverAlgebraicScale R p _)
  calc
    _ ≤ C * scale (g⁻¹ * (k : E)) ^ m * ‖v‖ :=
      mul_le_mul (hw ν hν _) (v.norm_coe_le_norm _) (norm_nonneg _)
        (mul_nonneg (zero_le_one.trans hC) (pow_nonneg hnon _))
    _ ≤ C * (T * scale g) ^ m * ‖v‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hnon hscale m)
        (zero_le_one.trans hC)) (norm_nonneg _)
    _ = _ := by simp only [mul_pow, mul_assoc]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] (μ : Measure E)

local notation "S" => CoverSchwartzSpace R p μ
local notation "L" => coverSchwartzDerivativeCLM R p μ
local notation "W" => coverWeightedDerivative R p
local notation "O" => coverSchwartzOrbitDerivative R p μ

omit [CompactSpace (R.coverMaximalCompact p)] [IsTopologicalGroup E] [BorelSpace E]
  [SecondCountableTopology E] in
/-- The weighted absolute value is integrable and its integral is the
zeroth derivative Schwartz seminorm of the given weight. -/
theorem coverSchwartzWeightedNorm_integrable_and_eq (f : S) (m : ℕ) :
    Integrable (fun g : E => scale g ^ m * ‖f.val g‖) μ ∧
      (∫ g, scale g ^ m * ‖f.val g‖ ∂μ) = ‖L [] m f‖ := by
  have h (g : E) : ‖W m (O f []) g‖ = scale g ^ m * ‖f.val g‖ := by
    change ‖(scale g : ℂ) ^ m * f.val (1⁻¹ * g)‖ = _
    simp only [inv_one, one_mul, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans (one_le_coverAlgebraicScale R p g))]
  have hm := (coverSchwartzOrbitDerivative_spec R p μ f).2.2 [] m
  have hae : (L [] m f : E → ℂ) =ᵐ[μ] W m (O f []) := MemLp.coeFn_toLp hm
  constructor
  · simpa only [← h] using (memLp_one_iff_integrable.mp hm).norm
  · rw [L1.norm_eq_integral_norm]
    exact integral_congr_ae (hae.mono fun g hg => (h g).symm.trans (congrArg norm hg).symm)

omit [CompactSpace (R.coverMaximalCompact p)] [IsTopologicalGroup E] [BorelSpace E]
  [SecondCountableTopology E] in
/-- The continuous orbit witness restricts to the value of the Schwartz test. -/
theorem continuous_coverSchwartzValue (f : S) : Continuous f.val := by
  have h := ((coverSchwartzOrbitDerivative_spec R p μ f).1 []).comp
    ((continuous_const (y := (1 : E))).prodMk (continuous_id : Continuous (id : E → E)))
  simpa only [comp_def, id_eq, coverSchwartzOrbitDerivative, iteratedRightDerivative,
    coverLeftRightOrbit, inv_one, one_mul] using h

include hp hP in
/-- A polynomial growth bound for the compact action gives Bochner integrability
and an integral bound in a single weighted Schwartz coordinate. -/
theorem coverMinimalSchwartz_integrable_and_le (ν : P.ComplexDual) (v : C(K, V))
    (f : S) {C : ℝ} (m : ℕ)
    (hbound : ∀ g : E, ‖π ν g v‖ ≤ C * scale g ^ m * ‖v‖) :
    Integrable (fun g => f.val g • π ν g v) μ ∧
      (∫ g, ‖f.val g • π ν g v‖ ∂μ) ≤ C * ‖v‖ * ‖L [] m f‖ := by
  have he : Continuous (fun g : E => (ν, g, v)) :=
    continuous_const.prodMk (continuous_id.prodMk continuous_const)
  have horbit := (P.continuous_coverMinimalCompactAction (V := V) p hp hP).comp he
  have hval : Continuous f.val := continuous_coverSchwartzValue p μ f
  have hF := hval.smul horbit
  have hmeas : AEStronglyMeasurable (fun g : E => f.val g • π ν g v) μ := by
    change AEStronglyMeasurable (f.val • (fun g : E => π ν g v)) μ
    simpa only [comp_def] using hF.aestronglyMeasurable
  obtain ⟨hi, hI⟩ := coverSchwartzWeightedNorm_integrable_and_eq p μ f m
  have hmajor (g : E) : ‖f.val g • π ν g v‖ ≤
      (C * ‖v‖) * (scale g ^ m * ‖f.val g‖) := by
    rw [norm_smul]
    calc
      _ ≤ ‖f.val g‖ * (C * scale g ^ m * ‖v‖) :=
        mul_le_mul_of_nonneg_left (hbound g) (norm_nonneg _)
      _ = _ := by ring
  have hb := hi.const_mul (C * ‖v‖)
  have hf := hb.mono' hmeas (Eventually.of_forall hmajor)
  refine ⟨hf, ?_⟩
  calc
    _ ≤ _ := integral_mono hf.norm hb hmajor
    _ = _ := by rw [integral_const_mul, hI]

include hp hP in
/-- A Schwartz test times the compact orbit is Bochner integrable. -/
theorem integrable_coverMinimalSchwartzAction (ν : P.ComplexDual) (v : C(K, V)) (f : S) :
    Integrable (fun g => f.val g • π ν g v) μ := by
  obtain ⟨C, _, m, hb⟩ := P.exists_norm_coverMinimalCompactAction_le
    (V := V) p hp hP (isCompact_singleton (x := ν))
  exact (P.coverMinimalSchwartz_integrable_and_le p hp hP μ ν v f m
    (fun g => hb ν rfl g v)).1

/-- Integrating the orbit of a fixed compact section defines a continuous
linear map of the Schwartz test. -/
def coverMinimalSchwartzIntegratedAction [CompleteSpace V]
    (ν : P.ComplexDual) (v : C(K, V)) :
    S →L[ℂ] C(K, V) := by
  let I : S →ₗ[ℂ] C(K, V) :=
    { toFun := fun f => ∫ g, f.val g • π ν g v ∂μ
      map_add' := fun f f' => by
        simpa only [Submodule.coe_add, Pi.add_apply, add_smul] using
          integral_add (P.integrable_coverMinimalSchwartzAction p hp hP μ ν v f)
            (P.integrable_coverMinimalSchwartzAction p hp hP μ ν v f')
      map_smul' := fun c f => by
        change (∫ g, (c * f.val g) • π ν g v ∂μ) = c • ∫ g, f.val g • π ν g v ∂μ
        simp only [mul_smul, integral_smul] }
  refine ⟨I, continuous_of_continuousAt_zero I ?_⟩
  obtain ⟨C, _, m, hbound⟩ := P.exists_norm_coverMinimalCompactAction_le
    (V := V) p hp hP (isCompact_singleton (x := ν))
  have hb (f : S) : ‖I f‖ ≤ C * ‖v‖ * ‖L [] m f‖ :=
    (norm_integral_le_integral_norm _).trans
      (P.coverMinimalSchwartz_integrable_and_le p hp hP μ ν v f m
        (fun g => hbound ν rfl g v)).2
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  let c := L [] m
  have hc : Continuous (fun f : S => (C * ‖v‖) * ‖c f‖) :=
    c.continuous.norm.const_mul (C * ‖v‖)
  simpa only [c.map_zero, norm_zero, mul_zero] using (hc.continuousAt (x := (0 : S))).tendsto

variable [CompleteSpace V]

@[simp] theorem coverMinimalSchwartzIntegratedAction_apply (ν : P.ComplexDual)
    (v : C(K, V)) (f : S) :
    P.coverMinimalSchwartzIntegratedAction p hp hP μ ν v f =
      ∫ g, f.val g • π ν g v ∂μ := rfl

include hp hP in
/-- Evaluation of the integrated action commutes with the Bochner integral
and agrees with the ambient normalized induced section. -/
theorem coverMinimalSchwartzIntegratedAction_apply_induced (ν : P.ComplexDual)
    (σ : P.coverM p →* (V →L[ℂ] V)) (F : P.inducedSmooth p σ ν)
    (v : C(K, V)) (hv : ∀ k : K, F.val k = v k) (f : S) (k : K) :
    Integrable (fun g : E => f.val g • F.val (g⁻¹ * (k : E))) μ ∧
      P.coverMinimalSchwartzIntegratedAction p hp hP μ ν v f k =
        ∫ g : E, f.val g • F.val (g⁻¹ * (k : E)) ∂μ := by
  simp_rw [← P.coverMinimalCompactAction_apply_induced p hp hP ν σ F v hv _ k]
  have hi := P.integrable_coverMinimalSchwartzAction p hp hP μ ν v f
  let ev := ContinuousMap.evalCLM ℂ (M := V) k
  exact ⟨ev.integrable_comp hi, (ev.integral_comp_comm hi).symm⟩

end Langlands.RealReductive.ParabolicPair
