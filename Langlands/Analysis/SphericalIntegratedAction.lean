import Langlands.Analysis.SphericalConvolutionMoments
import Langlands.Analysis.SymmetricMomentBound
import Langlands.Representation.Unitary.IntegratedConvolutionProof
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space

/-! # Spherical norm bounds for an integrated isometric action -/

noncomputable section

open Function MeasureTheory Filter Set
open scoped CompactlySupported ComplexConjugate Topology

set_option autoImplicit false

namespace Langlands.Analysis

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
  (π : G →* (E →L[ℂ] E))
  (hπnorm : ∀ (g : G) (v : E), ‖π g v‖ = ‖v‖)
  (hπcont : ∀ v : E, Continuous (fun g => π g v))

/-- The integrated action of a continuous compactly supported test function. -/
def compactlySupportedIntegratedAction (f : C_c(G, ℂ)) : E →L[ℂ] E :=
  integratedIsometricAction μ π hπnorm (fun v => (hπcont v).aestronglyMeasurable) f
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)

@[simp] theorem compactlySupportedIntegratedAction_apply (f : C_c(G, ℂ)) (v : E) :
    compactlySupportedIntegratedAction μ π hπnorm hπcont f v =
      ∫ g, f g • π g v ∂μ :=
  rfl

theorem inner_compactlySupportedIntegratedAction (f : C_c(G, ℂ)) (v w : E) :
    inner ℂ v (compactlySupportedIntegratedAction μ π hπnorm hπcont f w) =
      ∫ g, f g * inner ℂ v (π g w) ∂μ := by
  have hi := isometricActionIntegrand_integrable μ π hπnorm
    (fun v => (hπcont v).aestronglyMeasurable) f
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) w
  rw [compactlySupportedIntegratedAction_apply, ← integral_inner hi v]
  simp_rw [inner_smul_right]

variable [IsTopologicalGroup G] [LocallyCompactSpace G] [SigmaFinite μ] [μ.IsMulLeftInvariant]

theorem compactlySupportedIntegratedAction_convolution (f g : C_c(G, ℂ)) :
    compactlySupportedIntegratedAction μ π hπnorm hπcont
      (compactlySupportedMulConvolution μ f g) =
      compactlySupportedIntegratedAction μ π hπnorm hπcont f *
        compactlySupportedIntegratedAction μ π hπnorm hπcont g := by
  obtain ⟨_, heq⟩ := integratedActionConvolution G E μ π hπnorm
    (fun v => (hπcont v).aestronglyMeasurable) f g
    (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
    (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
  exact heq

private theorem compactlySupportedIntegratedAction_power (f : C_c(G, ℂ)) (n : ℕ) :
    compactlySupportedIntegratedAction μ π hπnorm hπcont
      (compactlySupportedMulConvolutionPowers μ f n) =
      compactlySupportedIntegratedAction μ π hπnorm hπcont f ^ (n + 1) := by
  induction n with
  | zero => simp [compactlySupportedMulConvolutionPowers]
  | succ n ih =>
    rw [compactlySupportedMulConvolutionPowers, compactlySupportedIntegratedAction_convolution, ih]
    exact (pow_succ' _ _).symm

omit [SigmaFinite μ] [μ.IsMulLeftInvariant] in
private theorem norm_compactlySupportedMulConvolutionPowers_le (f : C_c(G, ℂ)) (H : C_c(G, ℝ))
    (hf : ∀ x, ‖f x‖ ≤ H x) (n : ℕ) (x : G) :
    ‖compactlySupportedMulConvolutionPowers μ f n x‖ ≤
      compactlySupportedMulConvolutionPowers μ H n x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih => exact norm_compactlySupportedMulConvolution_le μ _ _ _ _ hf ih x

private theorem norm_moment_le (f : C_c(G, ℂ)) (H : C_c(G, ℝ)) (hf : ∀ x, ‖f x‖ ≤ H x)
    (v : E) (n : ℕ) :
    ‖inner ℂ v ((compactlySupportedIntegratedAction μ π hπnorm hπcont f ^ (n + 1)) v)‖ ≤
      ∫ x, compactlySupportedMulConvolutionPowers μ H n x * ‖inner ℂ v (π x v)‖ ∂μ := by
  rw [← compactlySupportedIntegratedAction_power, inner_compactlySupportedIntegratedAction]
  let g := compactlySupportedMulConvolutionPowers μ H n
  have hv : Continuous (fun x => ‖inner ℂ v (π x v)‖) := (continuous_const.inner (hπcont v)).norm
  have hg : Integrable (fun x => g x * ‖inner ℂ v (π x v)‖) μ :=
    (g.continuous.mul hv).integrable_of_hasCompactSupport g.hasCompactSupport.mul_right
  apply norm_integral_le_of_norm_le hg
  exact ae_of_all _ fun x => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_compactlySupportedMulConvolutionPowers_le μ f H hf n x) (norm_nonneg _)

section Spherical

variable [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure]
  {K : Subgroup G} [MeasurableSpace K] [CompactSpace K] [BorelSpace K]
  {ν : Measure K} [IsProbabilityMeasure ν] {φ : G → ℝ}
  (hφ : Continuous φ) (hprod : HasSphericalProduct ν φ)
  (hpos : ∀ x, 0 < φ x) (hinv : ∀ x, φ x⁻¹ = φ x)

include hφ hprod hpos hinv in
private theorem norm_compactlySupportedIntegratedAction_of_symmetric
    (f : C_c(G, ℂ)) (H : C_c(G, ℝ)) (hf : ∀ x, ‖f x‖ ≤ H x)
    (hleft : ∀ (k : K) x, H ((k : G) * x) = H x)
    (hright : ∀ (k : K) x, H (x * (k : G)) = H x)
    (hT : (compactlySupportedIntegratedAction μ π hπnorm hπcont f).toLinearMap.IsSymmetric)
    (v : E) (hv : ∀ p : ℝ, 2 < p → MemLp (fun x => inner ℂ v (π x v)) (ENNReal.ofReal p) μ) :
    ‖compactlySupportedIntegratedAction μ π hπnorm hπcont f v‖ ≤
      (∫ x, H x * φ x ∂μ) * ‖v‖ := by
  by_cases hH : H = 0
  · have hf' : f = 0 := by
      ext x
      exact norm_le_zero_iff.mp (by simpa [hH] using hf x)
    rw [hf', hH, compactlySupportedIntegratedAction_apply]
    simp
  have hH₀ (x : G) : 0 ≤ H x := (norm_nonneg (f x)).trans (hf x)
  obtain ⟨x, hx⟩ : ∃ x, H x ≠ 0 := by
    by_contra! h
    exact hH (CompactlySupportedContinuousMap.ext h)
  let M := ∫ x, H x ∂μ
  let c := ∫ x, H x * φ x ∂μ
  have hM : 0 < M := integral_pos_of_integrable_nonneg_nonzero H.continuous
    (H.continuous.integrable_of_hasCompactSupport H.hasCompactSupport) hH₀ hx
  have hc : 0 < c := integral_pos_of_integrable_nonneg_nonzero (x := x)
    (H.continuous.mul hφ)
    ((H.continuous.mul hφ).integrable_of_hasCompactSupport H.hasCompactSupport.mul_right)
    (fun y => mul_nonneg (hH₀ y) (hpos y).le) (mul_ne_zero hx (hpos x).ne')
  let b (p : ℝ) := M ^ (1 - 2 / p) * c ^ (2 / p)
  let T := compactlySupportedIntegratedAction μ π hπnorm hπcont f
  have hb (p : ℝ) : 0 ≤ b p := mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hc.le _)
  have hbound (p : ℝ) (hp : 2 < p) : ‖T v‖ ≤ b p * ‖v‖ := by
    have hcont : Continuous (fun x => ‖inner ℂ v (π x v)‖) :=
      (continuous_const.inner (hπcont v)).norm
    obtain ⟨D, _, hD⟩ :=
      sphericalConvolutionMoments G μ K ν φ hφ hprod hpos hinv H hH₀ hleft hright hc p hp
        _ hcont (fun _ => norm_nonneg _) (hv p hp).norm
    apply symmetricMomentBound E T.toLinearMap hT v (b p) D (hb p)
    intro n
    let m : ℕ := 2 ^ (n + 1)
    have hm : 0 < m := by dsimp [m]; positivity
    let j := m - 1
    have hj : j + 1 = m := Nat.sub_add_cancel hm
    change ‖inner ℂ v ((T.toLinearMap ^ m) v)‖ ≤ D * b p ^ m
    rw [← hj, ← ContinuousLinearMap.toLinearMap_pow]
    exact (norm_moment_le μ π hπnorm hπcont f H hf v j).trans (hD j)
  have hcont : ContinuousAt (fun p => b p * ‖v‖) 2 := by
    have he : ContinuousAt (fun p : ℝ => 2 / p) 2 :=
      continuousAt_const.div continuousAt_id (by norm_num)
    exact (((Real.continuous_const_rpow hM.ne').continuousAt.comp
      (continuousAt_const.sub he)).mul
      ((Real.continuous_const_rpow hc.ne').continuousAt.comp he)).mul continuousAt_const
  have hlim : ‖T v‖ ≤ b 2 * ‖v‖ := ge_of_tendsto (x := 𝓝[Set.Ioi (2 : ℝ)] 2)
    (hx := nhdsWithin_Ioi_neBot le_rfl)
    (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun p hp => hbound p hp)
  have hb₂ : b 2 = c := by norm_num [b]
  rwa [hb₂] at hlim

end Spherical

private def compactlySupportedInv {𝕜 : Type*} [Zero 𝕜] [TopologicalSpace 𝕜]
    (f : C_c(G, 𝕜)) : C_c(G, 𝕜) where
  toFun x := f x⁻¹
  continuous_toFun := f.continuous.comp continuous_inv
  hasCompactSupport' := f.hasCompactSupport.comp_isClosedEmbedding (Homeomorph.inv G).isClosedEmbedding

private def compactlySupportedStar (f : C_c(G, ℂ)) : C_c(G, ℂ) :=
  (compactlySupportedInv f).compLeft ⟨star, continuous_star⟩

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] in
private theorem compactlySupportedStar_apply (f : C_c(G, ℂ)) (x : G) :
    compactlySupportedStar f x = star (f x⁻¹) :=
  CompactlySupportedContinuousMap.compLeft_apply (star_zero ℂ) _ _

omit [LocallyCompactSpace G] [SigmaFinite μ] [μ.IsMulLeftInvariant] in
private theorem inner_compactlySupportedStar [μ.IsInvInvariant]
    (f : C_c(G, ℂ)) (v w : E) :
    inner ℂ (compactlySupportedIntegratedAction μ π hπnorm hπcont f v) w =
      inner ℂ v (compactlySupportedIntegratedAction μ π hπnorm hπcont (compactlySupportedStar f) w) := by
  have hinner (g : G) : inner ℂ (π g v) w = inner ℂ v (π g⁻¹ w) := by
    have hg := (LinearMap.norm_map_iff_inner_map_map (π g)).mp (hπnorm g) v (π g⁻¹ w)
    have hcancel : π g (π g⁻¹ w) = w := by
      change (π g * π g⁻¹) w = w
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    simpa only [hcancel] using hg
  calc
    _ = conj (inner ℂ w (compactlySupportedIntegratedAction μ π hπnorm hπcont f v)) :=
      (inner_conj_symm _ _).symm
    _ = ∫ g, conj (f g * inner ℂ w (π g v)) ∂μ := by
      rw [inner_compactlySupportedIntegratedAction, integral_conj]
    _ = ∫ g, star (f g) * inner ℂ v (π g⁻¹ w) ∂μ := by
      apply integral_congr_ae (ae_of_all _ fun g => ?_)
      rw [map_mul, inner_conj_symm, hinner]
      rfl
    _ = ∫ g, star (f g⁻¹) * inner ℂ v (π g w) ∂μ := by
      simpa only [inv_inv] using
        integral_inv_eq_self (fun g => star (f g⁻¹) * inner ℂ v (π g w)) μ
    _ = _ := by
      rw [inner_compactlySupportedIntegratedAction]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change star (f x⁻¹) * inner ℂ v (π x w) =
        compactlySupportedStar f x * inner ℂ v (π x w)
      rw [compactlySupportedStar_apply]

variable [μ.IsMulRightInvariant] [μ.IsOpenPosMeasure] [μ.IsInvInvariant]
  {K : Subgroup G} [MeasurableSpace K] [CompactSpace K] [BorelSpace K]
  {ν : Measure K} [IsProbabilityMeasure ν] {φ : G → ℝ}

/-- A nonnegative bi-invariant majorant bounds the integrated norm by its spherical integral. -/
theorem norm_compactlySupportedIntegratedAction_le_spherical
    (hφ : Continuous φ) (hprod : HasSphericalProduct ν φ)
    (hpos : ∀ x, 0 < φ x) (hinv : ∀ x, φ x⁻¹ = φ x)
    (f : C_c(G, ℂ)) (H : C_c(G, ℝ)) (hf : ∀ x, ‖f x‖ ≤ H x)
    (hleft : ∀ (k : K) x, H ((k : G) * x) = H x)
    (hright : ∀ (k : K) x, H (x * (k : G)) = H x)
    (v : E) (hv : ∀ p : ℝ, 2 < p → MemLp (fun x => inner ℂ v (π x v)) (ENNReal.ofReal p) μ) :
    ‖compactlySupportedIntegratedAction μ π hπnorm hπcont f v‖ ≤
      (∫ x, H x * φ x ∂μ) * ‖v‖ := by
  let F := compactlySupportedMulConvolution μ (compactlySupportedInv H) H
  let g := compactlySupportedMulConvolution μ (compactlySupportedStar f) f
  let A := compactlySupportedIntegratedAction μ π hπnorm hπcont f
  let B := compactlySupportedIntegratedAction μ π hπnorm hπcont g
  let c := ∫ x, H x * φ x ∂μ
  have hF : ∀ x, ‖g x‖ ≤ F x := by
    refine norm_compactlySupportedMulConvolution_le μ _ _ _ _ (fun x => ?_) hf
    rw [compactlySupportedStar_apply, norm_star]
    exact hf x⁻¹
  have hHi_left (k : K) (x : G) : compactlySupportedInv H ((k : G) * x) =
      compactlySupportedInv H x := by
    change H (((k : G) * x)⁻¹) = H x⁻¹
    rw [mul_inv_rev, ← Subgroup.coe_inv, hright]
  have hHi_right (k : K) (x : G) : compactlySupportedInv H (x * (k : G)) =
      compactlySupportedInv H x := by
    change H ((x * (k : G))⁻¹) = H x⁻¹
    rw [mul_inv_rev, ← Subgroup.coe_inv, hleft]
  have hF_left (k : K) (x : G) : F ((k : G) * x) = F x := by
    change (∫ y, compactlySupportedInv H y * H (y⁻¹ * ((k : G) * x)) ∂μ) = _
    rw [← integral_mul_left_eq_self _ (k : G)]
    simp only [hHi_left, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rfl
  have hF_right (k : K) (x : G) : F (x * (k : G)) = F x := by
    change (∫ y, compactlySupportedInv H y * H (y⁻¹ * (x * (k : G))) ∂μ) = _
    simp_rw [← mul_assoc, hright]
    rfl
  have hF_int : (∫ x, F x * φ x ∂μ) = c ^ 2 := by
    rw [integral_compactlySupportedMulConvolution_mul_spherical μ hφ hprod _ _ hHi_right, pow_two]
    congr 1
    change (∫ x, H x⁻¹ * φ x ∂μ) = c
    simpa only [hinv] using integral_inv_eq_self (fun x => H x * φ x) μ
  have hB (x y : E) : inner ℂ x (B y) = inner ℂ (A x) (A y) := by
    dsimp only [A, B, g]
    rw [compactlySupportedIntegratedAction_convolution]
    exact (inner_compactlySupportedStar μ π hπnorm hπcont f x (A y)).symm
  have hBsym : B.toLinearMap.IsSymmetric := by
    intro x y
    change inner ℂ (B x) y = inner ℂ x (B y)
    rw [hB x y, ← inner_conj_symm (B x) y, hB y x, inner_conj_symm]
  have hbound := norm_compactlySupportedIntegratedAction_of_symmetric μ π hπnorm hπcont
    hφ hprod hpos hinv g F hF hF_left hF_right hBsym v hv
  rw [hF_int] at hbound
  have hc : 0 ≤ c := integral_nonneg fun x => mul_nonneg ((norm_nonneg _).trans (hf x)) (hpos x).le
  apply (sq_le_sq₀ (norm_nonneg (A v)) (mul_nonneg hc (norm_nonneg v))).mp
  calc
    _ = ‖inner ℂ (A v) (A v)‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    _ = ‖inner ℂ v (B v)‖ := by rw [hB]
    _ ≤ ‖v‖ * ‖B v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (c ^ 2 * ‖v‖) := mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = _ := by ring

end Langlands.Analysis
