import Langlands.Shimura.Unitary.HarrisUnitaryRealQuotientDifferential
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # The norm-one quotient pairing on smooth functions -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.QuotientIntegration

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "QΔ" => LeftQuotient Δ
local notation "FΔ" => harrisUnitarySmoothQuotient n I d Δ

variable [CompactSpace (LeftQuotient Δ)] [MeasurableSpace (LeftQuotient Δ)]
  [BorelSpace (LeftQuotient Δ)]
  (μ : Measure (LeftQuotient Δ)) [IsFiniteMeasure μ]

private def smoothAsContinuousMap : FΔ →ₗ[ℂ] C(QΔ, ℂ) where
  toFun f := ⟨f.val, continuous_harrisUnitarySmoothQuotient Δ f⟩
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl

/-- View a smooth function on a compact quotient in its complex \(L^2\) space. -/
def harrisUnitarySmoothToL2 : FΔ →ₗ[ℂ] Lp ℂ 2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).toLinearMap.comp (smoothAsContinuousMap Δ)

theorem harrisUnitarySmoothToL2_injective [μ.IsOpenPosMeasure] :
    Function.Injective (harrisUnitarySmoothToL2 Δ μ) := by
  apply (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ).comp
  intro f g h
  apply Subtype.ext
  funext x
  exact congrArg (fun c : C(QΔ, ℂ) => c x) h

/-- The \(L^2\) pairing is linear in the first smooth function and conjugate-linear
in the second. -/
def harrisUnitarySmoothPairing : FΔ →ₗ[ℂ] FΔ →ₗ⋆[ℂ] ℂ where
  toFun f := (innerSLFlip ℂ (harrisUnitarySmoothToL2 Δ μ f)).toLinearMap.comp
    (harrisUnitarySmoothToL2 Δ μ)
  map_add' f g := by
    apply LinearMap.ext
    intro x
    change ⟪harrisUnitarySmoothToL2 Δ μ x, harrisUnitarySmoothToL2 Δ μ (f + g)⟫_ℂ = _
    rw [map_add, inner_add_right]
    rfl
  map_smul' c f := by
    apply LinearMap.ext
    intro x
    change ⟪harrisUnitarySmoothToL2 Δ μ x, harrisUnitarySmoothToL2 Δ μ (c • f)⟫_ℂ = _
    rw [map_smul, inner_smul_right]
    rfl

theorem harrisUnitarySmoothPairing_definite [μ.IsOpenPosMeasure] (f : FΔ)
    (h : harrisUnitarySmoothPairing Δ μ f f = 0) : f = 0 := by
  apply harrisUnitarySmoothToL2_injective Δ μ
  rw [map_zero]
  exact inner_self_eq_zero.mp h

/-- The diagonal of the smooth quotient pairing is a nonnegative real number. -/
theorem harrisUnitarySmoothPairing_re_nonneg (f : FΔ) :
    0 ≤ (harrisUnitarySmoothPairing Δ μ f f).re := by
  change 0 ≤ RCLike.re ⟪harrisUnitarySmoothToL2 Δ μ f, harrisUnitarySmoothToL2 Δ μ f⟫_ℂ
  exact inner_self_nonneg

theorem harrisUnitarySmoothPairing_eq_zero_of_re_eq_zero [μ.IsOpenPosMeasure] (f : FΔ)
    (h : (harrisUnitarySmoothPairing Δ μ f f).re = 0) : f = 0 := by
  apply harrisUnitarySmoothToL2_injective Δ μ
  rw [map_zero]
  exact (re_inner_self_nonpos (𝕜 := ℂ)).mp (le_of_eq h)

private theorem harrisUnitarySmoothToL2_ae (f : FΔ) :
    harrisUnitarySmoothToL2 Δ μ f =ᵐ[μ] f.val :=
  ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℂ) (smoothAsContinuousMap Δ f)

/-- The pairing is integration of the first function against the conjugate of
the second. -/
theorem harrisUnitarySmoothPairing_integral (f g : FΔ) :
    harrisUnitarySmoothPairing Δ μ f g = ∫ x, f.val x * conj (g.val x) ∂μ := by
  change ⟪harrisUnitarySmoothToL2 Δ μ g, harrisUnitarySmoothToL2 Δ μ f⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [harrisUnitarySmoothToL2_ae Δ μ f, harrisUnitarySmoothToL2_ae Δ μ g]
    with x hf hg
  rw [hf, hg, RCLike.inner_apply]

/-- Right translation simultaneously in both arguments preserves the pairing whenever
the quotient measure is invariant under that translation. -/
theorem harrisUnitarySmoothPairing_rightTranslate (a : HarrisUnitaryGroup n I d)
    (ha : MeasurePreserving (rightTranslate Δ a) μ μ) (f g : FΔ) :
    harrisUnitarySmoothPairing Δ μ (harrisUnitarySmoothRightAction n I d Δ a f)
      (harrisUnitarySmoothRightAction n I d Δ a g) =
        harrisUnitarySmoothPairing Δ μ f g := by
  let e : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ := Lp.compMeasurePreservingₗᵢ ℂ (rightTranslate Δ a) ha
  have hcomm (x : FΔ) :
      harrisUnitarySmoothToL2 Δ μ (harrisUnitarySmoothRightAction n I d Δ a x) =
        e (harrisUnitarySmoothToL2 Δ μ x) := by
    apply Lp.ext
    refine (harrisUnitarySmoothToL2_ae Δ μ _).trans ?_
    exact Filter.EventuallyEq.trans
      (ha.quasiMeasurePreserving.ae_eq_comp (harrisUnitarySmoothToL2_ae Δ μ x).symm)
      (Lp.coeFn_compMeasurePreserving (harrisUnitarySmoothToL2 Δ μ x) ha).symm
  change ⟪harrisUnitarySmoothToL2 Δ μ (harrisUnitarySmoothRightAction n I d Δ a g),
      harrisUnitarySmoothToL2 Δ μ (harrisUnitarySmoothRightAction n I d Δ a f)⟫_ℂ = _
  simp only [hcomm, e.inner_map_map]
  rfl

/-- The real infinitesimal action is skew-adjoint for an invariant finite
measure on the compact quotient. -/
theorem harrisUnitarySmoothPairing_realRightAction
    (hμ : ∀ a : HarrisUnitaryGroup n I d, MeasurePreserving (rightTranslate Δ a) μ μ)
    (Y : HarrisUnitaryLieModel n I d) (f g : FΔ) :
    harrisUnitarySmoothPairing Δ μ (harrisUnitaryRealRightAction Δ Y f) g =
      -harrisUnitarySmoothPairing Δ μ f (harrisUnitaryRealRightAction Δ Y g) := by
  let u := harrisUnitaryRealRightAction Δ Y f
  let v := harrisUnitaryRealRightAction Δ Y g
  let c : ℝ → HarrisUnitaryGroup n I d := fun t => harrisUnitaryExp n I d (t • Y)
  let F : QΔ → ℂ := fun x => f.val x * conj (g.val x)
  let D : QΔ → ℂ := fun x => u.val x * conj (g.val x) + f.val x * conj (v.val x)
  have hF : Continuous F :=
    (continuous_harrisUnitarySmoothQuotient Δ f).mul
      (continuous_harrisUnitarySmoothQuotient Δ g).star
  have hD : Continuous D :=
    ((continuous_harrisUnitarySmoothQuotient Δ u).mul
      (continuous_harrisUnitarySmoothQuotient Δ g).star).add
        ((continuous_harrisUnitarySmoothQuotient Δ f).mul
          (continuous_harrisUnitarySmoothQuotient Δ v).star)
  let Φ : ℝ → QΔ → ℂ := fun t => F ∘ rightTranslate Δ (c t)
  let Φ' : ℝ → QΔ → ℂ := fun t => D ∘ rightTranslate Δ (c t)
  have hΦc (t : ℝ) : Continuous (Φ t) := hF.comp (rightTranslate Δ (c t)).continuous
  have hΦ'c (t : ℝ) : Continuous (Φ' t) := hD.comp (rightTranslate Δ (c t)).continuous
  obtain ⟨C, hC⟩ := (isCompact_range hD).isBounded.exists_norm_le
  have hd (x : QΔ) (t : ℝ) : HasDerivAt (fun s => Φ s x) (Φ' t x) t :=
    (harrisUnitaryRealRightAction_hasDerivAt_exp Δ Y f x t).mul
      (harrisUnitaryRealRightAction_hasDerivAt_exp Δ Y g x t).star
  have hc : c 0 = 1 := by
    change harrisUnitaryExp n I d ((0 : ℝ) • Y) = 1
    rw [zero_smul]
    exact (Langlands.LinearLieGroup.isExpLieAlgebra_of_isClosed _
      (isClosed_harrisUnitaryGroup n I d)).expG_zero
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := (0 : ℝ)) (F := Φ) (F' := Φ') (bound := fun _ => C) Filter.univ_mem
    (Filter.Eventually.of_forall fun t => (hΦc t).aestronglyMeasurable)
    ((hΦc 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hΦ'c 0).aestronglyMeasurable
    (ae_of_all _ fun x t _ => hC _ ⟨rightTranslate Δ (c t) x, rfl⟩)
    (integrable_const C) (ae_of_all _ fun x t _ => hd x t)
  have hconst : (fun t => ∫ x, Φ t x ∂μ) = fun _ => harrisUnitarySmoothPairing Δ μ f g := by
    funext t
    rw [← harrisUnitarySmoothPairing_rightTranslate Δ μ (c t) (hμ _) f g]
    exact (harrisUnitarySmoothPairing_integral Δ μ (harrisUnitarySmoothRightAction n I d Δ (c t) f)
      (harrisUnitarySmoothRightAction n I d Δ (c t) g)).symm
  have hz : ∫ x, D x ∂μ = 0 := by
    have h := hi.2
    rw [hconst] at h
    simpa only [Φ', hc, Function.comp_def, rightTranslate_one] using
      h.unique (hasDerivAt_const 0 (harrisUnitarySmoothPairing Δ μ f g))
  apply eq_neg_of_add_eq_zero_left
  rw [harrisUnitarySmoothPairing_integral, harrisUnitarySmoothPairing_integral, ← integral_add]
  · exact hz
  · exact ((continuous_harrisUnitarySmoothQuotient Δ u).mul
      (continuous_harrisUnitarySmoothQuotient Δ g).star).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · exact ((continuous_harrisUnitarySmoothQuotient Δ f).mul
      (continuous_harrisUnitarySmoothQuotient Δ v).star).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

end Langlands.Shimura
