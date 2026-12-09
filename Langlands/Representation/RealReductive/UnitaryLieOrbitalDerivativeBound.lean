import Langlands.Analysis.DistributionFamilyIntegral
import Langlands.Representation.RealReductive.UnitaryExponentialOrbitalGerm
import Langlands.Representation.RealReductive.UnitaryHaarGrowth
import Langlands.Representation.RealReductive.UnitaryLieConjugatorBound

/-!
# Regular Lie orbital derivative bounds

On a bounded angle ball, derivatives of the Haar-integrated Lie orbital
test grow at most as a fixed inverse power of the minimum angle gap.
-/

open Filter Function Langlands.Analysis Langlands.Shimura MeasureTheory
  MeasureTheory.Measure Set Topology
open scoped Classical ContDiff ENNReal Matrix.Norms.Operator

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} {p : ι → ℕ}

local notation "A" => ProductMatrices ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Angles" => TorusAngles ι n

open private unitaryMatrices_inv from Langlands.Representation.RealReductive.UnitaryRegularOrbital

local instance : Norm (A →L[ℝ] A) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ)

local instance : Norm (Angles →L[ℝ] A) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℝ)

/-- Local smoothness and an inverse-gap bound on the derivative of order `j`
of an angular function in the ball of radius `r`. -/
def HasUnitaryLieAngleDerivativeBound (φ : Angles → ℂ) (r : ℝ) (j N : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (θ : Angles),
    0 < δ → δ ≤ 1 → ‖θ‖ ≤ r → HasUnitaryLieAngleSeparation δ θ →
    ContDiffAt ℝ ∞ φ θ ∧ ‖iteratedFDeriv ℝ j φ θ‖ ≤ C * (δ⁻¹) ^ N

private theorem eventually_unitaryLieAngleSeparation_half {δ : ℝ} {θ : Angles}
    (hδ : 0 < δ) (hθ : HasUnitaryLieAngleSeparation δ θ) :
    ∀ᶠ ψ in 𝓝 θ, HasUnitaryLieAngleSeparation (δ / 2) ψ := by
  unfold HasUnitaryLieAngleSeparation
  simp only [eventually_all]
  intro i k l hkl
  have hc : Continuous (fun ψ : Angles => |ψ (i, k) - ψ (i, l)|) :=
    ((continuous_apply (i, k)).sub (continuous_apply (i, l))).abs
  exact (hc.continuousAt.eventually_const_lt
    ((half_lt_self hδ).trans_le (hθ i k l hkl))).mono fun _ h => h.le

private theorem norm_unitaryLieAngleConjugation_le {C : ℝ} (hC : 0 ≤ C)
    (hinv : ∀ g : G, ‖unitaryMatrices ι n p g⁻¹‖ ≤ C * ‖unitaryMatrices ι n p g‖)
    (g : G) :
    ‖unitaryLieAngleConjugation g‖ ≤
      (C * ‖(torusAngleMap ι n).toContinuousLinearMap‖) * ‖unitaryMatrices ι n p g‖ ^ 2 := by
  let T := (torusAngleMap ι n).toContinuousLinearMap
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hC T.opNorm_nonneg) (sq_nonneg _))
  intro θ
  change ‖unitaryMatrices ι n p g⁻¹ * T θ * unitaryMatrices ι n p g‖ ≤ _
  calc
    _ ≤ (‖unitaryMatrices ι n p g⁻¹‖ * ‖T θ‖) * ‖unitaryMatrices ι n p g‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (C * ‖unitaryMatrices ι n p g‖ * (‖T‖ * ‖θ‖)) * ‖unitaryMatrices ι n p g‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hinv g) (T.le_opNorm θ) (norm_nonneg _) (by positivity)) (norm_nonneg _)
    _ = _ := by
      change C * ‖unitaryMatrices ι n p g‖ * (‖T‖ * ‖θ‖) * ‖unitaryMatrices ι n p g‖ =
        (C * ‖T‖) * ‖unitaryMatrices ι n p g‖ ^ 2 * ‖θ‖
      ring

private theorem smoothCompactFamily_unitaryLieAngleConjugation {K : Set G}
    (hK : IsCompact K) {F : A → ℂ} (hF : ContDiff ℝ ∞ F) :
    SmoothCompactFamily (fun (g : K) => F ∘ unitaryLieAngleConjugation g.val) := by
  refine ⟨fun g => hF.comp (unitaryLieAngleConjugation g.val).contDiff, ?_,
    ⟨univ, (isCompact_iff_compactSpace.mp hK).isCompact_univ, by simp⟩⟩
  intro j
  let L : K × Angles → Angles →L[ℝ] A :=
    fun q => unitaryLieAngleConjugation q.1.val
  have hL : Continuous L :=
    continuous_unitaryLieAngleConjugation.comp (continuous_subtype_val.comp continuous_fst)
  have hX : Continuous (fun q : K × Angles => L q q.2) := hL.clm_apply continuous_snd
  let comp := ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin j => Angles) (fun _ : Fin j => A) ℂ
  have hc : Continuous (fun q : K × Angles => comp (fun _ => L q)) :=
    comp.cont.comp (continuous_pi fun _ => hL)
  have hj : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  convert hc.clm_apply ((hF.continuous_iteratedFDeriv
    hj).comp hX)
    using 1
  funext q
  exact (L q).iteratedFDeriv_comp_right hF q.2 hj

set_option maxHeartbeats 800000 in
/-- Each angular derivative of the Lie orbital integral has polynomial
growth in the inverse angle gap. Compact support restricts the integral
near each regular point to one matrix ball. -/
theorem hasUnitaryLieAngleDerivativeBound_integral (μ : Measure G) [IsHaarMeasure μ]
    {F : A → ℂ} (hF : ContDiff ℝ ∞ F) (hK : HasCompactSupport F)
    {r : ℝ} (hr : 0 ≤ r) (j : ℕ) :
    HasUnitaryLieAngleDerivativeBound (unitaryLieTorusOrbitGroupIntegral μ F) r j
      (n * (2 * j + 2 * Module.finrank ℝ A)) := by
  obtain ⟨s₀, hs₀⟩ := hK.isBounded.exists_norm_le
  let s := max 1 s₀
  have hs : ∀ x ∈ tsupport F, ‖x‖ ≤ s := fun x hx => (hs₀ x hx).trans (le_max_right _ _)
  let U := (productUnitaryInvolution ι n p).linear.toContinuousLinearMap
  let C := max 1 ‖U‖
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hInv (g : G) : ‖unitaryMatrices ι n p g⁻¹‖ ≤ C * ‖unitaryMatrices ι n p g‖ := by
    rw [unitaryMatrices_inv]
    exact (U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  obtain ⟨B, hB, hMass⟩ := exists_measure_matrixBall_le_polynomial
    (unitaryMatricesHom (ι := ι) (n := n) (p := p)) isClosedEmbedding_unitaryMatrices
    (show 1 ≤ C from le_max_left _ _) hInv μ
  obtain ⟨M, hM, hFbound⟩ := hK.exists_bound_iteratedFDeriv hF j
  let Q : ℝ := max 1 (n : ℝ) * (2 * (1 + (r + 1) + s)) ^ n
  have hQ : 1 ≤ Q := by
    apply one_le_mul_of_one_le_of_one_le (le_max_left _ _)
    exact one_le_pow₀ (by dsimp [s]; linarith [le_max_left (1 : ℝ) s₀])
  let L := C * ‖(torusAngleMap ι n).toContinuousLinearMap‖
  have hL : 0 ≤ L := mul_nonneg hC (ContinuousLinearMap.opNorm_nonneg _)
  let d := 2 * Module.finrank ℝ A
  refine ⟨M * L ^ j * B.toReal * Q ^ (2 * j + d), by positivity, ?_⟩
  intro δ θ hδ hδ₁ hθ hsep
  let R := Q * (δ⁻¹) ^ n
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le hQ
    (one_le_pow₀ ((one_le_inv₀ hδ).2 hδ₁))
  let K : Set G := {g | ‖unitaryMatrices ι n p g‖ ≤ R}
  have hcompact : IsCompact K := by
    have hK' : K = (unitaryMatrices ι n p) ⁻¹' Metric.closedBall 0 R := by
      ext g
      simp only [K, mem_ofPred_eq, mem_preimage, Metric.mem_closedBall, dist_zero_right]
    rw [hK']
    exact isClosedEmbedding_unitaryMatrices.isCompact_preimage (isCompact_closedBall (0 : A) R)
  have hmeas : MeasurableSet K := hcompact.isClosed.measurableSet
  let ν : Measure K := μ.comap Subtype.val
  have hν : ν univ = μ K := by
    rw [Measure.comap_apply Subtype.val Subtype.coe_injective
      (fun _ => MeasurableSet.subtype_image hmeas) _ MeasurableSet.univ]
    simp
  have : IsFiniteMeasure ν := ⟨hν.symm ▸ hcompact.measure_lt_top⟩
  have : SecondCountableTopology A := by
    change SecondCountableTopology (ι → Fin n → Fin n → ℂ)
    infer_instance
  have : SecondCountableTopology G :=
    isClosedEmbedding_unitaryMatrices.isEmbedding.secondCountableTopology
  let J : Angles → ℂ := fun ψ => ∫ g : K, F (unitaryLieAngleConjugation g.val ψ) ∂ν
  have hloc : unitaryLieTorusOrbitGroupIntegral μ F =ᶠ[𝓝 θ] J := by
    have hr' : ∀ᶠ ψ in 𝓝 θ, ‖ψ‖ < r + 1 :=
      continuous_norm.continuousAt.eventually_lt_const (hθ.trans_lt (lt_add_one r))
    filter_upwards [hr', eventually_unitaryLieAngleSeparation_half hδ hsep] with ψ hψ hψsep
    have hsub := integral_subtype_comap (μ := μ) hmeas
      (fun g : G => F (unitaryLieAngleConjugation g ψ))
    refine Eq.trans ?_ hsub.symm
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (μ := μ) ?_).symm
    intro g hg
    by_contra hn
    apply hg
    have hb := norm_unitaryMatrices_le_of_lieAngleConjugation g ψ (half_pos hδ)
      ((half_le_self hδ.le).trans hδ₁) hψsep hψ.le
      (hs _ (subset_tsupport _ hn))
    change ‖unitaryMatrices ι n p g‖ ≤ R
    have hrad : (1 + (r + 1) + s) / (δ / 2) = (2 * (1 + (r + 1) + s)) * δ⁻¹ := by
      rw [div_div_eq_mul_div, div_eq_mul_inv]
      ring
    simpa only [hrad, mul_pow, ← mul_assoc, R, Q] using hb
  have hFam := smoothCompactFamily_unitaryLieAngleConjugation (p := p) hcompact hF
  refine ⟨(contDiff_integral_family (μ := ν) hFam).contDiffAt.congr_of_eventuallyEq hloc, ?_⟩
  rw [(hloc.iteratedFDeriv ℝ j).eq_of_nhds, show iteratedFDeriv ℝ j J θ =
    ∫ g : K, iteratedFDeriv ℝ j (F ∘ unitaryLieAngleConjugation g.val) θ ∂ν from
      congrFun (iteratedFDeriv_integral_family (μ := ν) hFam j) θ]
  have hpull (g : K) : ‖iteratedFDeriv ℝ j (F ∘ unitaryLieAngleConjugation g.val) θ‖ ≤
      M * (L * R ^ 2) ^ j := by
    let Tg := unitaryLieAngleConjugation g.val
    have hTg : ‖Tg‖ ≤ L * R ^ 2 := (norm_unitaryLieAngleConjugation_le hC hInv g.val).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) g.property 2) hL)
    have hj : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
    calc
      _ = ‖(iteratedFDeriv ℝ j F (Tg θ)).compContinuousLinearMap (fun _ => Tg)‖ :=
        congrArg norm (Tg.iteratedFDeriv_comp_right hF θ hj)
      _ ≤ ‖iteratedFDeriv ℝ j F (Tg θ)‖ * ‖Tg‖ ^ j := by
        have h := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ j F (Tg θ)) (fun _ => Tg)
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
        exact h
      _ ≤ _ := mul_le_mul (hFbound j le_rfl (Tg θ)) (pow_le_pow_left₀ Tg.opNorm_nonneg hTg _)
        (pow_nonneg Tg.opNorm_nonneg _) hM
  have hball : ν.real univ ≤ B.toReal * R ^ d := by
    rw [measureReal_def, hν]
    have hb : μ K ≤ B * ENNReal.ofReal R ^ d := hMass R hR
    have hfinite : B * ENNReal.ofReal R ^ d ≠ ⊤ :=
      ENNReal.mul_ne_top hB.ne (by finiteness)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal
      (zero_le_one.trans hR)] using ENNReal.toReal_mono hfinite hb
  calc
    _ ≤ (M * (L * R ^ 2) ^ j) * ν.real univ :=
      norm_integral_le_of_norm_le_const (Eventually.of_forall hpull)
    _ ≤ (M * (L * R ^ 2) ^ j) * (B.toReal * R ^ d) :=
      mul_le_mul_of_nonneg_left hball (by positivity)
    _ = (M * L ^ j * B.toReal) * R ^ (2 * j + d) := by
      rw [mul_pow, ← pow_mul, pow_add]
      ring
    _ = _ := by
      have hRp : R ^ (2 * j + d) = Q ^ (2 * j + d) * (δ⁻¹) ^ (n * (2 * j + d)) := by
        change (Q * (δ⁻¹) ^ n) ^ (2 * j + d) = _
        rw [mul_pow, ← pow_mul]
      simp only [hRp, mul_assoc, d]

end

end Langlands.RealReductive
