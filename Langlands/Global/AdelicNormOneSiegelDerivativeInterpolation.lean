import Langlands.Global.AdelicNormOneSiegelDerivativeDecay
import Langlands.Global.AdelicNormOneAmbientWordAdjoint
import Mathlib.Analysis.Calculus.MeanValue

/-! # Rapid logarithmic decay from tempered bounds on derivative words -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj NNReal Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global

open GroupScheme Automorphic.GroupSchemeFunctions AdelicGroupPoints AdelicSiegelFactors
  InfiniteAdelicGroupPoints PositiveRealTorus RestrictionSplitCentre

private theorem norm_derivative_le_of_two_derivatives {f v a : ℝ → ℂ} {s A B : ℝ}
    (hs : 0 < s) (hB : 0 ≤ B)
    (hf : ∀ t ∈ Icc 0 s, HasDerivAt f (v t) t)
    (hv : ∀ t ∈ Icc 0 s, HasDerivAt v (a t) t)
    (hval : ∀ t ∈ Icc 0 s, ‖f t‖ ≤ A)
    (hacc : ∀ t ∈ Icc 0 s, ‖a t‖ ≤ B) :
    ‖v 0‖ ≤ 2 * A / s + B * s := by
  have h0 : (0 : ℝ) ∈ Icc 0 s := ⟨le_rfl, hs.le⟩
  have h1 : s ∈ Icc 0 s := ⟨hs.le, le_rfl⟩
  have hvar (t : ℝ) (ht : t ∈ Icc 0 s) : ‖v t - v 0‖ ≤ B * s := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hv r hr).hasDerivWithinAt) hacc (convex_Icc 0 s) h0 ht
    rw [sub_zero, Real.norm_of_nonneg ht.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht.2 hB)
  let g (t : ℝ) := f t - t • v 0
  have hg (t : ℝ) (ht : t ∈ Icc 0 s) : HasDerivWithinAt g (v t - v 0) (Icc 0 s) t := by
    have hlin : HasDerivAt (fun r : ℝ => r • v 0) (v 0) t := by
      simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (v 0)
    exact ((hf t ht).sub hlin).hasDerivWithinAt
  have herr := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hvar (convex_Icc 0 s) h0 h1
  rw [sub_zero, Real.norm_of_nonneg hs.le] at herr
  have he : s • v 0 = (f s - f 0) - (g s - g 0) := by
    simp only [g, zero_smul, sub_zero]
    abel
  have h := calc
    ‖v 0‖ * s = ‖s • v 0‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le, mul_comm]
    _ ≤ ‖f s - f 0‖ + ‖g s - g 0‖ := by rw [he]; exact norm_sub_le _ _
    _ ≤ 2 * A + B * s * s := by
      have h := (norm_sub_le (f s) (f 0)).trans (add_le_add (hval s h1) (hval 0 h0))
      linarith
  calc
    ‖v 0‖ ≤ (2 * A + B * s * s) / s := (le_div_iff₀ hs).mpr h
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hs.ne']

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "W" => smoothModel F d
local notation "D" => adelicIteratedDirectionalValue hsmooth
local notation "σ" => adelicLogHeight F G rho

/-- Every archimedean derivative word of a smooth positive-centre-invariant function
is rapidly decreasing on norm-one Siegel sets if the function is and all the derivative
words satisfy logarithmic tempered bounds on Siegel chambers. -/
def NormOneSiegelDerivativeInterpolationStatement : Prop :=
  IsConnectedReductive G → IsClosedSubgroup rho →
    ∀ f : A → ℂ, IsAdelicSmoothFunction F G f →
      IsLeftInvariantUnder F G (canonicalSubgroup F G) f →
      HasNormOneSiegelRapidDecay rho f →
      (∀ w : List W, HasUniformSiegelTemperedBound rho (fun _ : Unit => D w f)) →
      ∀ w : List W, HasNormOneSiegelRapidDecay rho (D w f)

set_option maxHeartbeats 2600000 in
theorem normOneSiegelDerivativeInterpolation : NormOneSiegelDerivativeInterpolationStatement rho hsmooth := by
  classical
  intro hG hrho f hf hCentre hRapid hGrowth w
  let e := intrinsicNormOneDecomposition F G hG
  let proj (s : A) : A := (e.symm s).2.val
  have hProj : Continuous proj := continuous_subtype_val.comp (continuous_snd.comp e.symm.continuous)
  have hproject (v : List W) (x s : A) : D v f (x * s) = D v f (x * proj s) := by
    let z := positivePointMap F G (canonicalTorus F G) (canonicalComponent F G) (e.symm s).1
    have hz : z ∈ canonicalSubgroup F G := by
      rw [canonicalSubgroup_eq_imageSubgroup F G]
      exact ⟨(e.symm s).1.val, (e.symm s).1.property, rfl⟩
    have hsz : z * proj s = s := by
      rw [← intrinsicNormOneDecomposition_apply]
      exact e.apply_symm_apply s
    have heq : x * s = z * (x * proj s) := calc
      x * s = x * (z * proj s) := congrArg (x * ·) hsz.symm
      _ = z * (x * proj s) := by
        rw [← mul_assoc, Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G hz) x,
          mul_assoc]
    rw [heq, ← ConstantTermDecay.adelicIteratedDirectionalValue_leftMul, funext (hCentre z hz)]
  induction w with
  | nil => simpa only [adelicIteratedDirectionalValue_nil] using hRapid
  | cons X w ih =>
    intro T i ν T₀ j hsetup C t Ω hΩ n
    obtain ⟨c, ε, S, hε, hc0, hS, hcS, hcDeriv⟩ := exists_ambientDirectionalCurve hsmooth X
    let U := proj '' S
    have hU : IsCompact U := hS.image hProj
    obtain ⟨L, hL, hBack⟩ := exists_adelicLogHeight_mul_le rho hrho hU.inv
    obtain ⟨M, hM, hForward⟩ := exists_adelicLogHeight_mul_le rho hrho hU
    obtain ⟨Y, hY, hYmem⟩ :=
      exists_isCompact_siegelPoint_eq_mul hG hsetup rho hrho C t (hΩ.mul hU)
    obtain ⟨k, hk⟩ := hGrowth (X :: X :: w)
    obtain ⟨B, hB⟩ := hk T i ν T₀ j hsetup t Y hY
    obtain ⟨b, hb, hbnd⟩ := ih T i ν T₀ j hsetup C t (Ω * U) (hΩ.mul hU) (2 * n + k)
    let V := b * L ^ (2 * n + k)
    let Z := max B 0 * M ^ k
    have hV : 0 ≤ V := mul_nonneg hb (pow_nonneg (zero_le_one.trans hL) _)
    have hZ : 0 ≤ Z := mul_nonneg (le_max_right _ _) (pow_nonneg (zero_le_one.trans hM) _)
    refine ⟨2 * V / (ε / 2) + Z * (ε / 2), by positivity, fun a x hx hxOne => ?_⟩
    let δ := Real.sqrt (siegelModulus F G T i ν T₀ j a)
    let p := σ x ^ n
    let r := σ x ^ k
    let s := (ε / 2) / (p * r)
    have hδ : 0 ≤ δ := Real.sqrt_nonneg _
    have hp : 1 ≤ p := one_le_pow₀ (one_le_adelicLogHeight rho x)
    have hr : 1 ≤ r := one_le_pow₀ (one_le_adelicLogHeight rho x)
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    have hs : 0 < s := div_pos (half_pos hε) (mul_pos hp0 hr0)
    have hsε : s < ε := (div_le_self (half_pos hε).le (one_le_mul_of_one_le_of_one_le hp hr)).trans_lt
      (half_lt_self hε)
    have hball (u : ℝ) (hu : u ∈ Icc 0 s) : u ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
      exact hu.2.trans_lt hsε
    have hCh : a ∈ PositiveRealTorus.weakSimpleRootChamber F T₀ T j G i ν t := by
      obtain ⟨_, _, _, _, _, _, ha, _, _, _, _, _⟩ := hx
      exact ha
    have hshift (u : ℝ) (hu : u ∈ Icc 0 s) :
        proj (c u) ∈ U ∧ x * proj (c u) ∈ H ∧
          IsSiegelPoint F G T i ν T₀ j C t (Ω * U) a (x * proj (c u)) := by
      have hmem : proj (c u) ∈ U := mem_image_of_mem proj (hcS u (Metric.ball_subset_closedBall (hball u hu)))
      refine ⟨hmem, (normOneSubgroup F G).mul_mem hxOne (e.symm (c u)).2.property, ?_⟩
      obtain ⟨z, hz, u', hu', m, hm, ha, q, hq, y, hy, hx'⟩ := hx
      exact ⟨z, hz, u', hu', m, hm, ha, q, hq, y * proj (c u), mul_mem_mul hy hmem,
        by rw [hx', mul_assoc]⟩
    have hval (u : ℝ) (hu : u ∈ Icc 0 s) : ‖D w f (x * c u)‖ ≤ V * δ / (p * p * r) := by
      obtain ⟨hy, hyOne, hyS⟩ := hshift u hu
      let y := x * proj (c u)
      have hPow (z : ℝ) : z ^ (2 * n + k) = z ^ n * z ^ n * z ^ k := by
        rw [two_mul, pow_add, pow_add]
      have hσ : σ x ≤ L * σ y := by
        have h := hBack y (proj (c u))⁻¹ (Set.inv_mem_inv.mpr hy)
        simpa only [y, mul_inv_cancel_right] using h
      have h := hbnd a y hyS hyOne
      rw [hproject]
      apply (le_div_iff₀ (by positivity : 0 < p * p * r)).mpr
      calc
        ‖D w f y‖ * (p * p * r) ≤ ‖D w f y‖ * (L * σ y) ^ (2 * n + k) := by
          rw [← hPow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (zero_le_one.trans (one_le_adelicLogHeight rho x)) hσ _) (norm_nonneg _)
        _ = (‖D w f y‖ * σ y ^ (2 * n + k)) * L ^ (2 * n + k) := by rw [mul_pow]; ring
        _ ≤ V * δ := by
          exact (mul_le_mul_of_nonneg_right h (pow_nonneg (zero_le_one.trans hL) _)).trans_eq (by
            dsimp only [V, δ]; ring)
    have hacc (u : ℝ) (hu : u ∈ Icc 0 s) : ‖D (X :: X :: w) f (x * c u)‖ ≤ Z * δ * r := by
      obtain ⟨hy, hyOne, hyS⟩ := hshift u hu
      let y := x * proj (c u)
      obtain ⟨v, hv, heq⟩ := hYmem a y hyS hyOne
      have hg := hB () a hCh v hv
      rw [← heq] at hg
      rw [hproject]
      calc
        ‖D (X :: X :: w) f y‖ ≤ B * δ * σ y ^ k := hg
        _ ≤ max B 0 * δ * (M * σ x) ^ k :=
          mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)
            (pow_le_pow_left₀ (zero_le_one.trans (one_le_adelicLogHeight rho y)) (hForward x _ hy) _)
            (pow_nonneg (zero_le_one.trans (one_le_adelicLogHeight rho y)) _)
            (mul_nonneg (le_max_right _ _) hδ)
        _ = Z * δ * r := by rw [mul_pow]; dsimp only [Z, r]; ring
    have hmain := norm_derivative_le_of_two_derivatives hs (by positivity : 0 ≤ Z * δ * r)
      (fun u hu => hcDeriv f hf w x u (hball u hu))
      (fun u hu => hcDeriv f hf (X :: w) x u (hball u hu)) hval hacc
    rw [hc0, mul_one] at hmain
    calc
      ‖D (X :: w) f x‖ * p ≤ (2 * (V * δ / (p * p * r)) / s + Z * δ * r * s) * p :=
        mul_le_mul_of_nonneg_right hmain hp0.le
      _ = (2 * V / (ε / 2) + Z * (ε / 2)) * δ := by
        dsimp only [s]
        field_simp [hp0.ne', hr0.ne', hε.ne']

end Langlands.Global
