import Langlands.Analysis.HilbertLpPowerBound
import Langlands.Analysis.NonnegativeConvolutionPower
import Langlands.Analysis.ConvolutionIntegral
import Langlands.Representation.Unitary.IntegratedConvolutionProof
import Mathlib.MeasureTheory.Function.L2Space

/-! # Spherical bounds for integrated tempered operators -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace ComplexConjugate

set_option autoImplicit false

namespace Langlands.Analysis

variable {G : Type*} [Group G] [MeasurableSpace G]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (μ : Measure G)

variable (π : G →* (H →L[ℂ] H))
  (hπ : ∀ g v w, ⟪π g v, π g w⟫_ℂ = ⟪v, w⟫_ℂ)
  (hπm : ∀ v, AEStronglyMeasurable (fun g => π g v) μ)

omit [MeasurableSpace G] [CompleteSpace H] in
include hπ in
private theorem unitary_norm (g : G) : ∀ v, ‖π g v‖ = ‖v‖ :=
  (LinearMap.norm_map_iff_inner_map_map (π g)).2 (hπ g)

local notation "op" => integratedIsometricAction μ π (unitary_norm π hπ) hπm
local notation "conv" => Langlands.Hecke.convolutionIntegral μ
local notation "nconv" => nonnegativeConvolution μ

section

variable [MeasurableMul₂ G] [MeasurableInv G]
  [SFinite μ] [Measure.IsMulLeftInvariant μ] [Measure.IsInvInvariant μ]

omit [MeasurableMul₂ G] [SFinite μ] [Measure.IsMulLeftInvariant μ] in
private theorem integrable_conj_inv {f : G → ℂ} (hf : Integrable f μ) :
    Integrable (fun g => conj (f g⁻¹)) μ := by
  have hi := hf.comp_inv
  exact hi.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hi.aestronglyMeasurable)
    (Eventually.of_forall fun _ => by simp)

omit [MeasurableMul₂ G] [SFinite μ] [Measure.IsMulLeftInvariant μ] in
private theorem integratedIsometricAction_conj_inv {f : G → ℂ} (hf : Integrable f μ) :
    op (fun g => conj (f g⁻¹)) (integrable_conj_inv μ hf) = star (op f hf) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  have hcancel (g : G) : π g (π g⁻¹ w) = w := by
    change (π g * π g⁻¹) w = w
    rw [← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have hinner (g : G) : ⟪π g v, w⟫_ℂ = ⟪v, π g⁻¹ w⟫_ℂ := by
    simpa only [hcancel] using hπ g v (π g⁻¹ w)
  have hv := isometricActionIntegrand_integrable μ π (unitary_norm π hπ) hπm _
    (integrable_conj_inv μ hf) v
  have hw := isometricActionIntegrand_integrable μ π (unitary_norm π hπ) hπm _ hf w
  calc
    _ = conj ⟪w, op (fun g => conj (f g⁻¹)) (integrable_conj_inv μ hf) v⟫_ℂ :=
      (inner_conj_symm _ _).symm
    _ = ∫ g, f g⁻¹ * ⟪v, π g⁻¹ w⟫_ℂ ∂μ := by
      simp only [integratedIsometricAction_apply, ← integral_inner hv, ← integral_conj,
        inner_conj_symm, inner_smul_left, Complex.conj_conj, hinner]
    _ = ∫ g, f g * ⟪v, π g w⟫_ℂ ∂μ :=
      integral_inv_eq_self (fun g => f g * ⟪v, π g w⟫_ℂ) μ
    _ = _ := by
      simp only [integratedIsometricAction_apply, ← integral_inner hw, inner_smul_right]

omit [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [Measure.IsMulLeftInvariant μ]
  [Measure.IsInvInvariant μ] in
private theorem convolutionIntegral_enorm_le (f g : G → ℂ) (z : G) :
    ‖conv f g z‖ₑ ≤ nconv (fun x => ‖f x‖ₑ) (fun x => ‖g x‖ₑ) z := by
  simpa only [Langlands.Hecke.convolutionIntegral, nonnegativeConvolution,
    MeasureTheory.mlconvolution, enorm_mul] using
    enorm_integral_le_lintegral_enorm (μ := μ) (fun x => f x * g (x⁻¹ * z))

private def convolutionIntegralIterate (f : G → ℂ) : ℕ → G → ℂ
  | 0 => f
  | n + 1 => conv f (convolutionIntegralIterate f n)

omit [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [Measure.IsMulLeftInvariant μ]
  [Measure.IsInvInvariant μ] in
private theorem convolutionIntegralIterate_enorm_le {f : G → ℂ} {F : G → ℝ≥0∞}
    (hF : ∀ x, ‖f x‖ₑ ≤ F x) :
    ∀ n x, ‖convolutionIntegralIterate μ f n x‖ₑ ≤ nonnegativeConvolutionIterate μ F n x
  | 0, x => hF x
  | n + 1, x => (convolutionIntegral_enorm_le μ f (convolutionIntegralIterate μ f n) x).trans
      (nonnegativeConvolution_mono μ hF (convolutionIntegralIterate_enorm_le hF n) x)

omit [Measure.IsInvInvariant μ] in
private theorem integratedIsometricAction_iterate {f : G → ℂ} (hf : Integrable f μ) :
    ∀ n, ∃ hi : Integrable (convolutionIntegralIterate μ f n) μ,
      op (convolutionIntegralIterate μ f n) hi = op f hf ^ (n + 1)
  | 0 => ⟨hf, (pow_one _).symm⟩
  | n + 1 => by
      obtain ⟨hi, hpow⟩ := integratedIsometricAction_iterate hf n
      obtain ⟨h, hc⟩ := integratedActionConvolution G H μ π (unitary_norm π hπ) hπm
        f (convolutionIntegralIterate μ f n) hf hi
      refine ⟨h, ?_⟩
      calc
        _ = op f hf * op (convolutionIntegralIterate μ f n) hi := hc
        _ = _ := by rw [hpow]; exact (pow_succ' _ (n + 1)).symm

end

variable {K : Subgroup G} (ν : Measure K)

/-- Spherical majorization of an integrated operator under `Lᵖ` hypotheses on
diagonal matrix coefficients for all `p > 2`. -/
def TemperedConvolutionOperatorBoundStatement [MeasurableMul₂ G] [MeasurableInv G]
    [SFinite μ] [Measure.IsMulLeftInvariant μ] [Measure.IsInvInvariant μ]
    [IsProbabilityMeasure ν] : Prop :=
  ∀ (S : Submodule ℂ H), Dense (S : Set H) →
    (∀ v ∈ S, ∀ p : ℝ, 2 < p →
      MemLp (fun g => ⟪v, π g v⟫_ℂ) (ENNReal.ofReal p) μ) →
    ∀ (f : G → ℂ) (hf : Integrable f μ) (F w : G → ℝ≥0∞),
      Measurable F → Measurable w → (∀ x, ‖f x‖ₑ ≤ F x) →
      (∀ (k : K) x, F ((k : G) * x) = F x) →
      (∀ (k : K) x, F (x * (k : G)) = F x) →
      (∀ x, w x⁻¹ = w x) → HasSphericalProductFormula ν w →
      (∫⁻ x, F x ∂μ) < ⊤ → (∫⁻ x, F x * w x ∂μ) < ⊤ →
      ∀ C : ℝ≥0∞, C < ⊤ →
        (let W := nconv (fun x => F x⁻¹) F
         ∀ x, nconv W W x ≤ C * w x) →
        ENNReal.ofReal ‖op f hf‖ ≤ ∫⁻ x, F x * w x ∂μ

variable [MeasurableMul₂ G] [MeasurableInv G] [SFinite μ] [Measure.IsMulLeftInvariant μ]
  [Measure.IsInvInvariant μ] [IsProbabilityMeasure ν]

set_option maxHeartbeats 500000 in
theorem temperedConvolutionOperatorBound : TemperedConvolutionOperatorBoundStatement μ π hπ hπm ν := by
  intro S hS hLp f hf F w hF hw hdom hFl hFr hws hproduct hmass hweighted C hC hWW
  let F' (x : G) := F x⁻¹
  let W := nconv F' F
  have hF' : Measurable F' := hF.comp measurable_inv
  have hW : Measurable W := measurable_nonnegativeConvolution μ hF' hF
  have hWs (x : G) : W x⁻¹ = W x := by
    simpa only [W, F', inv_inv] using nonnegativeConvolution_inv μ F' F x
  have hWl (k : K) (x : G) : W ((k : G) * x) = W x := by
    exact nonnegativeConvolution_leftInvariant μ (k := (k : G)) (fun y => by
      simpa only [F', mul_inv_rev, Subgroup.coe_inv] using hFr k⁻¹ y⁻¹) x
  let M := ∫⁻ x, F x ∂μ
  let J := ∫⁻ x, F x * w x ∂μ
  have hM : (∫⁻ x, W x ∂μ) = M ^ 2 := by
    rw [nonnegativeConvolution_mass μ hF' hF]
    simp only [F', lintegral_inv_eq_self, pow_two, M]
  have hJ : (∫⁻ x, W x * w x ∂μ) = J ^ 2 := by
    rw [nonnegativeConvolution_spherical μ ν hF' hF hw hFl hproduct]
    have h : (∫⁻ x, F' x * w x ∂μ) = J := by
      calc
        _ = ∫⁻ x, F x⁻¹ * w x⁻¹ ∂μ := lintegral_congr fun x => by rw [hws x]
        _ = J := lintegral_inv_eq_self (fun x => F x * w x) (μ := μ)
    rw [h, pow_two]
  have hJfin : J ≠ ⊤ := hweighted.ne
  suffices hn : ‖op f hf‖ ≤ J.toReal by
    change ENNReal.ofReal ‖op f hf‖ ≤ J
    rw [← ENNReal.ofReal_toReal hJfin]
    exact ENNReal.ofReal_le_ofReal hn
  by_contra! hbad
  obtain ⟨b, hb, hb'⟩ := exists_between hbad
  have hb0 : 0 < b := ENNReal.toReal_nonneg.trans_lt hb
  let B := b ^ 2
  have hB : 0 < B := pow_pos hb0 _
  let A := (M ^ 2).toReal + 1
  have hA : 0 < A := by dsimp [A]; positivity
  let D := (C.toReal + 1) / B ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hW1 : (∫⁻ x, W x ∂μ) ≤ ENNReal.ofReal A := by
    rw [hM, ← ENNReal.ofReal_toReal (ENNReal.pow_ne_top hmass.ne)]
    exact ENNReal.ofReal_le_ofReal (by dsimp [A]; linarith)
  have hW2 : (∫⁻ x, W x * w x ∂μ) ≤ ENNReal.ofReal B := by
    rw [hJ, ← ENNReal.ofReal_toReal hJfin, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ENNReal.toReal_nonneg hb.le _)
  have hconst : C ≤ ENNReal.ofReal D * ENNReal.ofReal B ^ 2 := by
    rw [← ENNReal.ofReal_pow hB.le, ← ENNReal.ofReal_mul hD.le,
      show D * B ^ 2 = C.toReal + 1 by dsimp [D]; exact div_mul_cancel₀ _ (pow_pos hB _).ne']
    exact (ENNReal.ofReal_toReal hC.ne).ge.trans (ENNReal.ofReal_le_ofReal (by linarith))
  let T := star (op f hf) * op f hf
  let f' (x : G) := conj (f x⁻¹)
  let u := conv f' f
  have hfu : ∀ x, ‖u x‖ₑ ≤ W x := by
    intro x
    refine (convolutionIntegral_enorm_le μ f' f x).trans
      (nonnegativeConvolution_mono μ ?_ hdom x)
    intro y
    simpa only [f', F', RCLike.enorm_conj] using hdom y⁻¹
  obtain ⟨hu, hop⟩ := integratedActionConvolution G H μ π (unitary_norm π hπ) hπm
    f' f (integrable_conj_inv μ hf) hf
  have hT : op u hu = T := by
    exact hop.trans (congrArg (· * op f hf) (integratedIsometricAction_conj_inv μ π hπ hπm hf))
  have hTS : IsSelfAdjoint T := by
    change star T = T
    simp [T, star_mul]
  have hbound : ‖T‖ ≤ B := by
    apply hilbertLpPowerBound μ T hTS S hS A B D hA hB hD
    intro v hv
    let c (x : G) := ‖⟪v, π x v⟫_ℂ‖ₑ
    refine ⟨c, (hLp v hv 3 (by norm_num)).aestronglyMeasurable.enorm, ?_, ?_⟩
    · intro p hp
      have hp0 : 0 < p := by linarith
      simpa only [ENNReal.toReal_ofReal hp0.le] using lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top (hLp v hv p hp).eLpNorm_lt_top
    · intro n
      let k : ℕ := 2 ^ (n + 1)
      have hk : 2 ≤ k := by
        change 2 ≤ 2 ^ n * 2
        have hpos := Nat.two_pow_pos n
        omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
      have hindex : 2 ^ (n + 1) = m + 2 := by exact hm.trans (Nat.add_comm ..)
      let d := nonnegativeConvolutionIterate μ W (m + 1)
      have hdmeas : Measurable d := measurable_nonnegativeConvolutionIterate μ hW _
      refine ⟨d, hdmeas.aemeasurable, ?_, ?_, ?_⟩
      · rw [lintegral_nonnegativeConvolutionIterate μ hW, hindex, ENNReal.ofReal_pow hA.le]
        exact pow_le_pow_left' hW1 (m + 2)
      · simp only [ENNReal.rpow_two, hindex, ENNReal.ofReal_mul hD.le,
          ENNReal.ofReal_pow hB.le, ENNReal.ofReal_pow (sq_nonneg B)]
        calc
          _ ≤ C * (∫⁻ x, W x * w x ∂μ) ^ (m + m + 2) :=
            nonnegativeConvolutionPowerMoments μ ν W w hW hw hWs hWl hproduct C hWW m
          _ ≤ (ENNReal.ofReal D * ENNReal.ofReal B ^ 2) * ENNReal.ofReal B ^ (m + m + 2) :=
            mul_le_mul' hconst (pow_le_pow_left' hW2 _)
          _ = _ := by
            rw [mul_assoc, ← pow_add, ← pow_mul]
            congr 2
            omega
      · obtain ⟨hi, hpow⟩ := integratedIsometricAction_iterate μ π hπ hπm (f := u) hu (m + 1)
        rw [hT] at hpow
        rw [show 2 ^ (n + 1) = m + 1 + 1 from hindex, ← hpow, integratedIsometricAction_apply,
          ← integral_inner (isometricActionIntegrand_integrable μ π (unitary_norm π hπ) hπm _ hi v)]
        simp only [inner_smul_right, ofReal_norm]
        refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun x => ?_)
        rw [enorm_mul, mul_comm]
        exact mul_le_mul' le_rfl (convolutionIntegralIterate_enorm_le μ hfu _ x)
  have hsq : ‖op f hf‖ ^ 2 ≤ b ^ 2 := by
    rw [sq, ← ContinuousLinearMap.norm_adjoint_comp_self]
    exact hbound
  exact (not_lt_of_ge hsq) (pow_lt_pow_left₀ hb' hb0.le (by decide : 2 ≠ 0))

end Langlands.Analysis
