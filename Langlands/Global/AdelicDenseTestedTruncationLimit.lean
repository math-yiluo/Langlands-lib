import Langlands.Global.AdelicTruncationSectorGeometry

/-! # Extending the tested truncation limit across a spectral exceptional set -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Metric
open scoped CategoryTheory.MonObj ContDiff Topology

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

/-- In the presence of the comparable-increment bound, smooth tests may initially
be restricted to a dense open subset of the generic region. -/
def DenseTestedTruncationLimitStatement : Prop :=
  ∀ {n m nZ : ℕ} (eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ))
    (eZ : RealCharacterDual F (fam.P fam.top) ≃ₗ[ℝ] (Fin nZ → ℝ))
    (dx : Measure (Fin n → ℝ)) [IsFiniteMeasureOnCompacts dx] [dx.IsOpenPosMeasure]
    (U U₀ : Set (Fin n → ℝ)), IsOpen U → IsOpen U₀ → U₀ ⊆ U → Dense U₀ →
    ∀ (f : (Fin m → ℝ) → fam.positiveSplitComponent fam.top → (Fin n → ℝ) → ℂ)
      (δ R : ℝ), 0 < δ → 0 < R →
    (∀ T, fam.IsRegularTruncationParameter R T → 1 ≤ ‖eT T‖) →
    let C := fam.truncationSector eT δ
    let regular (t : Fin m → ℝ) := fam.IsRegularTruncationParameter R (eT.symm t)
    let l := comap (fun t : Fin m → ℝ => ‖t‖) atTop ⊓ 𝓟 C
    let weight (k : ℕ) (z : fam.positiveSplitComponent fam.top) :=
      1 + ‖eZ (characterLog F (fam.P fam.top) z.val)‖ ^ k
    (∀ z, ∀ᶠ t in l, ContinuousOn (f t z) U) →
    (∀ A ⊆ U, Bornology.IsBounded A → ∃ (B ε : ℝ) (k : ℕ), 0 ≤ B ∧ 0 < ε ∧
      ∀ z, ∀ x ∈ A, ∀ t ∈ C, ∀ s ∈ C, regular t → ‖s‖ ≤ ‖t‖ →
        dist (f t z x) (f (t + s) z x) ≤ B * Real.exp (-ε * ‖t‖) * weight k z) →
    (∀ z (β : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ β → HasCompactSupport β → tsupport β ⊆ U₀ →
      Tendsto (fun t => ∫ x, β x • f t z x ∂dx) l (𝓝 0)) →
    ∀ z (β : (Fin n → ℝ) → ℝ), ContDiff ℝ ∞ β → HasCompactSupport β → tsupport β ⊆ U →
      Tendsto (fun t => ∫ x, β x • f t z x ∂dx) l (𝓝 0)

set_option maxHeartbeats 2100000 in
/-- Obtain the exponential bound on the dense testing region, pass it to the compact
support by continuity, then integrate against an arbitrary test on the generic region. -/
theorem denseTestedTruncationLimit : fam.DenseTestedTruncationLimitStatement := by
  intro n m nZ eT eZ dx _ _ U U₀ hU hU₀ hsub hDense f δ R hδ hR hreg C regular l weight
    hC hInc hTest z β hβ hβc hSupp
  obtain ⟨r, hr⟩ := (show IsCompact (tsupport β) from hβc).isBounded.subset_ball (0 : Fin n → ℝ)
  obtain ⟨B, ε, k, _, hε, hEst⟩ := fam.norm_le_of_tested_truncationIncrements eT eZ dx U₀ hU₀
    f δ R hδ hR hreg (fun w => (hC w).mono fun _ h => h.mono hsub)
    (fun A hA => hInc A (hA.trans hsub)) hTest (ball 0 r) isBounded_ball
  let W := ball (0 : Fin n → ℝ) r ∩ U
  have hW : IsOpen W := isOpen_ball.inter hU
  have hNorm : Tendsto (fun t : Fin m → ℝ => ‖t‖) l atTop := tendsto_comap.mono_left inf_le_left
  have hSector : ∀ᶠ t in l, t ∈ C :=
    (eventually_principal.mpr (subset_rfl : C ⊆ C)).filter_mono (inf_le_right : l ≤ 𝓟 C)
  let factor := B * weight k z * (∫ x, ‖β x‖ ∂dx)
  have hLim : Tendsto (fun t : Fin m → ℝ => factor * Real.exp (-ε * ‖t‖)) l (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (hNorm.const_mul_atTop_of_neg (neg_neg_of_pos hε))
    simpa only [Function.comp_apply, mul_zero] using h.const_mul factor
  apply squeeze_zero_norm' _ hLim
  filter_upwards [hC z, hSector, hNorm.eventually_ge_atTop (R / δ)] with t htC ht htN
  have htR : regular t := fam.isRegularTruncationParameter_of_mem_truncationSector eT hδ ht htN
  let b := B * Real.exp (-ε * ‖t‖) * weight k z
  have hb (x : Fin n → ℝ) (hx : x ∈ W) : ‖f t z x‖ ≤ b := by
    have hcl := hDense.open_subset_closure_inter hW hx
    exact ContinuousWithinAt.closure_le hcl
      ((htC.norm x hx.2).mono (inter_subset_left.trans inter_subset_right))
      continuousWithinAt_const (fun y hy => hEst z y ⟨hy.1.1, hy.2⟩ t ht htR)
  have hβI : Integrable β dx := hβ.continuous.integrable_of_hasCompactSupport hβc
  calc
    ‖∫ x, β x • f t z x ∂dx‖ ≤ ∫ x, ‖β x‖ * b ∂dx := by
      apply norm_integral_le_of_norm_le (hβI.norm.mul_const b)
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ tsupport β
      · rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hb x ⟨hr hx, hSupp hx⟩) (norm_nonneg _)
      · simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul, norm_zero, zero_mul, le_rfl]
    _ = factor * Real.exp (-ε * ‖t‖) := by rw [integral_mul_const]; unfold b factor; ring

end Langlands.Global.StandardParabolicFamily
