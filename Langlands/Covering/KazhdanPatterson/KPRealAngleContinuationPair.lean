import Langlands.Covering.KazhdanPatterson.KPRealLinearAngleInverse
import Langlands.Covering.KazhdanPatterson.KPRealRotationFiniteSpan

/-! # Opposite scalar angle continuations at real places -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Set
open Langlands.Archimedean.RealBlockFourierFinite
open Langlands.Archimedean.RealBlockMultiplier
open Langlands.Archimedean.RealSwapLandingRankOne
open Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
open scoped Real _root_.Topology

local notation "R" => KPRealRotationCircle

private theorem linearAngle_preserves {ε D : ℕ} {F : ℝ → ℂ}
    (hp : ∀ t, F (t + π) = (-1 : ℂ) ^ ε * F t) (u : ℂ) :
    kpRealLinearAngleValue ε D 0 F u ∈ trigPoly D ∧
      ∀ t, kpRealLinearAngleValue ε D 0 F u (t + π) =
        (-1 : ℂ) ^ ε * kpRealLinearAngleValue ε D 0 F u t := by
  have hper : Function.Periodic F (2 * π) := by
    intro t
    rw [show t + 2 * π = t + π + π by ring, hp, hp, ← mul_assoc, ← pow_add,
      Even.neg_one_pow ⟨ε, rfl⟩, one_mul]
  have he (k : ℤ) : expMode k π * coeff k F = (-1 : ℂ) ^ ε * coeff k F := by
    rw [← coeff_comp_add hper, show (fun t => F (t + π)) = (-1 : ℂ) ^ ε • F from funext hp,
      coeff_smul]
  let a := fun k : ℤ => coeff k F * genericMultiplier u (ε : ℤ) k
  have h : kpRealLinearAngleValue ε D 0 F u = Complex.I ^ ε • ((2 * (π : ℂ))⁻¹ •
      ∑ k ∈ Finset.Icc (-(D : ℤ)) D, a k • expMode k) := by
    funext t
    simp only [kpRealLinearAngleValue, rotationFourierMultiplier, zero_add, Pi.smul_apply,
      smul_eq_mul, Finset.sum_apply, a]
  rw [h]
  constructor
  · exact (trigPoly D).smul_mem _ ((trigPoly D).smul_mem _ ((trigPoly D).sum_mem fun k hk =>
      (trigPoly D).smul_mem _ (expMode_mem_trigPoly (abs_le.mpr (Finset.mem_Icc.mp hk)))))
  intro t
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have ht : expMode k (t + π) = expMode k t * expMode k π := by
    simp only [expMode, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]
  rw [ht]
  dsimp only [a]
  linear_combination Complex.I ^ ε * (2 * (π : ℂ))⁻¹ * genericMultiplier u (ε : ℤ) k *
    expMode k t * he k

private theorem quadraticAngle_evaluation (δ t : ℝ) {F : C(R, ℂ)}
    (hF : ContDiff ℝ 1 (fun t : ℝ => F (t : R))) {u : ℂ} (hu : 0 < u.re) :
    gammaReal.denominator (2 * u + 1) * kpRealRotationNormalizedAngle δ F u (t : R) =
      gammaReal.denominator (2 * u) * ∫ θ in Ioo 0 π,
        (Real.sin θ : ℂ) ^ (u - 1) * F ((θ + (δ + t) : ℝ) : R) := by
  let A := fun θ : ℝ => kpRealRotationTranslate ((θ + δ : ℝ) : R) F
  have hc : Continuous A := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : ℝ × R => F (((p.1 + δ : ℝ) : R) + p.2))
    exact F.continuous.comp (((AddCircle.continuous_mk' (4 * π)).comp
      (continuous_fst.add continuous_const)).add continuous_snd)
  obtain ⟨_, _, hi⟩ := exists_differentiable_modeIntegral 0
  have hw : IntegrableOn (fun θ => (Real.sin θ : ℂ) ^ (u - 1)) (Ioo 0 π) := by
    refine (hi u hu).1.congr_fun (fun θ _ => ?_) measurableSet_Ioo
    simp [modeIntegrand, expMode]
  have hI : IntegrableOn (angleIntegrand A u) (Ioo 0 π) := by
    refine hw.smul_bdd ‖F‖ hc.aestronglyMeasurable (Filter.Eventually.of_forall fun θ => ?_)
    exact (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun x => F.norm_coe_le_norm _
  let L : C(R, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ (t : R)
  have h := congrArg L (kpRealRotationNormalizedAngle_spec δ hF hu)
  rw [map_smul, map_smul, ← L.integral_comp_comm hI, add_comm 1] at h
  simp only [L, A, ContinuousMap.evalCLM_apply, angleIntegrand, ContinuousMap.smul_apply,
    kpRealRotationTranslate_apply, smul_eq_mul, ← AddCircle.coe_add, add_assoc] at h
  exact h

/-- The two rotation models for a compact-finite real amplitude, with Tate shift `ε`. -/
def KPRealAngleAmplitude (n ε : ℕ) (F : ℝ → ℂ) : Prop :=
  (n = 1 ∧ ε < 2 ∧ (∃ D, F ∈ trigPoly D) ∧ ∀ t, F (t + π) = (-1 : ℂ) ^ ε * F t) ∨
  (n = 2 ∧ ε = 0 ∧ ∃ G : C(R, ℂ), F = (fun t : ℝ => G (t : R)) ∧
    ContDiff ℝ 1 F ∧ FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun a : R => kpRealRotationTranslate a G)) ∧
    kpRealRotationTranslate ((2 * π : ℝ) : R) G = -G)

/-- The forward angle integral at all rotations and the reverse angle integral
at the origin have normalized holomorphic continuations. Their composite at
opposite parameters recovers the original amplitude times the degree. -/
def KPRealAngleContinuationPairStatement : Prop :=
  ∀ (n ε : ℕ) (F : ℝ → ℂ), KPRealAngleAmplitude n ε F →
  ∃ H : ℂ → ℝ → ℂ,
    (∀ t, DifferentiableOn ℂ (fun u => H u t) {u | -1 < (n : ℝ) * u.re}) ∧
    (∀ (u : ℂ), 0 < u.re → ∀ t,
      gammaReal.denominator (n * u + ε + 1) * H u t = gammaReal.denominator (n * u + ε) *
        ∫ θ in Ioo 0 π, (Real.sin θ : ℂ) ^ (u - 1) * F (θ + t)) ∧
    ∀ (u : ℂ), -1 < (n : ℝ) * u.re → (n : ℝ) * u.re < 1 →
      Continuous (H u) ∧ ∃ J : ℂ → ℂ,
        DifferentiableOn ℂ J {v | -1 < (n : ℝ) * v.re} ∧
        (∀ (v : ℂ), 0 < v.re →
          gammaReal.denominator (n * v + ε + 1) * J v = gammaReal.denominator (n * v + ε) *
            ∫ θ in Ioo 0 π, (Real.sin θ : ℂ) ^ (v - 1) * H u (θ - π)) ∧
        J (-u) = n * F 0

theorem kpRealAngleContinuationPair : KPRealAngleContinuationPairStatement := by
  intro n ε F hF
  rcases hF with ⟨rfl, hε, ⟨D, hD⟩, hp⟩ | ⟨rfl, rfl, G, rfl, hs, hf, hp⟩
  · simp only [Nat.cast_one, one_mul]
    obtain ⟨hd, hi, hinv⟩ := kpRealLinearAngleInverse ε D hε F hD hp
    refine ⟨kpRealLinearAngleValue ε D 0 F, hd 0, fun u hu t => ?_, fun u hu hu' => ?_⟩
    · simpa only [zero_add] using hi 0 t u hu
    obtain ⟨htrig, hpar⟩ := linearAngle_preserves (D := D) hp u
    obtain ⟨hd', hi', _⟩ := kpRealLinearAngleInverse ε D hε _ htrig hpar
    refine ⟨continuous_of_mem_trigPoly htrig, _, hd' (-π) 0, fun v hv => ?_, ?_⟩
    · simpa only [add_zero, sub_eq_add_neg] using hi' (-π) 0 v hv
    · simpa only [sub_zero] using congrFun (hinv 0 u hu hu') 0
  · simp only [Nat.cast_ofNat, Nat.cast_zero, add_zero]
    have he : {v : ℂ | -1 < 2 * v.re} = {v | -(1 / 2 : ℝ) < v.re} := by
      ext v
      simp only [mem_ofPred_eq]
      constructor <;> intro hv <;> linarith
    rw [he]
    refine ⟨fun u t => kpRealRotationNormalizedAngle 0 G u (t : R), fun t => ?_,
      fun u hu t => ?_, fun u hu hu' => ?_⟩
    · let L : C(R, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ (t : R)
      exact L.differentiable.comp_differentiableOn
        (differentiableOn_kpRealRotationNormalizedAngle 0 hs)
    · simpa only [zero_add] using quadraticAngle_evaluation 0 t hs hu
    obtain ⟨hs', hinv⟩ := kpRealRotationFiniteSpan 0 G hs hf u (by linarith)
    let L : C(R, ℂ) →L[ℂ] ℂ := ContinuousMap.evalCLM ℂ ((0 : ℝ) : R)
    refine ⟨hs'.continuous, L ∘ kpRealRotationNormalizedAngle (-π)
      (kpRealRotationNormalizedAngle 0 G u), L.differentiable.comp_differentiableOn
        (differentiableOn_kpRealRotationNormalizedAngle (-π) hs'), fun v hv => ?_, ?_⟩
    · simpa only [Function.comp_apply, L, ContinuousMap.evalCLM_apply, add_zero, sub_eq_add_neg] using quadraticAngle_evaluation (-π) 0 hs' hv
    · simpa only [Function.comp_apply, L, ContinuousMap.evalCLM_apply, sub_zero, ContinuousMap.smul_apply, smul_eq_mul] using
        DFunLike.congr_fun (hinv hp (by linarith)) ((0 : ℝ) : R)

end Langlands.KazhdanPatterson
