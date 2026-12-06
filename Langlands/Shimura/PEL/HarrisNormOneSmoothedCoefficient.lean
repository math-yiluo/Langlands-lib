import Langlands.Analysis.CompactLinearParameterIntegralProof
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Shimura.PEL.HarrisNormOneBumpTests

/-! # Smoothness of a Harris coefficient with a compactly smoothed vector -/

noncomputable section

open Algebra Filter NumberField MeasureTheory MeasureTheory.Measure Set
open scoped ContDiff InnerProductSpace Matrix.Norms.Elementwise Pointwise TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G₁" => ↥(normOne σ)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "p" => (fun g : G₁ => pointMatrices D C g.val)

private theorem integrable_smoothingVector (μ : Measure G₁) [IsHaarMeasure μ]
    (P : RealRepresentation.{u,v,w,h} D C) (φ : M → ℂ)
    (hφ : Continuous φ) (hφc : HasCompactSupport (φ ∘ p)) (x : P.Space) :
    Integrable (fun g : G₁ => φ (p g) • P.action g.val x) μ := by
  let a (g : G₁) : P.Space := P.action g.val x
  have ha : Continuous a :=
    P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
  have hp : Continuous p := (isClosedEmbedding_pointMatrices_normOne D C).continuous
  exact ((hφ.comp hp).smul ha).integrable_of_hasCompactSupport (hφc.smul_right (f' := a))

private theorem integral_smoothedInverseCoefficient (μ : Measure G₁) [IsHaarMeasure μ]
    (P : RealRepresentation.{u,v,w,h} D C) (φ : M → ℂ)
    (hφ : Continuous φ) (hφc : HasCompactSupport (φ ∘ p)) (x y : P.Space) (g : G₁) :
    ⟪y, P.action g.val⁻¹ (∫ k : G₁, φ (p k) • P.action k.val x ∂μ)⟫_ℂ =
      ∫ k : G₁, ⟪y, P.action k.val x⟫_ℂ * φ (p (g * k)) ∂μ := by
  let : Module.Finite ℚ A := D.finite_rat
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let L : P.Space →L[ℂ] ℂ := (innerSL ℂ y).comp (P.action g.val⁻¹)
  let f (k : G₁) := φ (p k) • P.action k.val x
  calc
    _ = ∫ k, L (f k) ∂μ :=
      (L.integral_comp_comm (integrable_smoothingVector D C μ P φ hφ hφc x)).symm
    _ = ∫ k, L (f (g * k)) ∂μ := (integral_mul_left_eq_self (fun k => L (f k)) g).symm
    _ = _ := by
      apply integral_congr_ae (Eventually.of_forall fun k => ?_)
      have ha : P.action g.val⁻¹ (P.action (g * k).val x) = P.action k.val x := by
        change P.action g.val⁻¹ (P.action (g.val * k.val) x) = P.action k.val x
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_left]
      change ⟪y, P.action g.val⁻¹ (φ (p (g * k)) • P.action (g * k).val x)⟫_ℂ = _
      rw [map_smul, ha, inner_smul_right, mul_comm]

/-- Inverse coefficients with a vector smoothed by an ambient smooth function whose
restriction is compactly supported admit smooth local extensions on the norm-one group. -/
def HarrisNormOneSmoothedCoefficientStatement : Prop :=
  ∀ (μ : Measure G₁) [IsHaarMeasure μ],
  ∀ (P : RealRepresentation.{u,v,w,h} D C) (φ : M → ℂ),
    ContDiff ℝ ∞ φ → HasCompactSupport (φ ∘ p) →
    ∀ x y : P.Space, IsSmoothOnNormOne σ
      (fun g => ⟪y, P.action g.val⁻¹ (∫ k : G₁, φ (p k) • P.action k.val x ∂μ)⟫_ℂ)

theorem harrisNormOneSmoothedCoefficient :
    HarrisNormOneSmoothedCoefficientStatement.{u,v,w,h} D C := by
  intro μ hμ P φ hφ hφc x y d b g₀
  let : IsHaarMeasure μ := hμ
  let : Module.Finite ℚ A := D.finite_rat
  let : T2Space G₁ := t2Space_normOne σ
  let : ProperSpace M := FiniteDimensional.proper ℝ M
  let B : (Fin d → ℝ) →L[ℝ] M :=
    ((D.realMatrixEquiv C).toLinearMap.comp b.symm.toLinearMap).toContinuousLinearMap
  have hB (g : G₁) : B (b g.val.realElement) = p g := by
    change D.realMatrixEquiv C (b.symm (b g.val.realElement)) = _
    rw [b.symm_apply_apply]
    rfl
  let U := B ⁻¹' Metric.ball (p g₀) 1
  have hU : IsOpen U := Metric.isOpen_ball.preimage B.continuous
  have hg₀ : b g₀.val.realElement ∈ U := by
    change B (b g₀.val.realElement) ∈ Metric.ball (p g₀) 1
    rw [hB]
    exact Metric.mem_ball_self zero_lt_one
  let V := p ⁻¹' Metric.closedBall (p g₀) 1
  have hV : IsCompact V :=
    (isClosedEmbedding_pointMatrices_normOne D C).isProperMap.isCompact_preimage
      (isCompact_closedBall _ _)
  let k := V⁻¹ * tsupport (φ ∘ p)
  have hk : IsCompact k := hV.inv.mul hφc
  let f (g : G₁) : ℂ := ⟪y, P.action g.val x⟫_ℂ
  have hf : Continuous f := continuous_const.inner
    (P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const))
  let R : M →L[ℝ] ((Fin d → ℝ) →L[ℝ] M) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      ((LinearMap.mul ℝ M).flip.compl₂ B.toLinearMap)).toContinuousLinearMap
  let L (g : G₁) := R (p g)
  have hL : Continuous L := R.continuous.comp (isClosedEmbedding_pointMatrices_normOne D C).continuous
  let J (z : Fin d → ℝ) : ℂ := ∫ g in k, f g * φ (L g z) ∂μ
  have hJ : ContDiffOn ℝ ∞ J U :=
    (Langlands.Analysis.compactLinearParameterIntegral G₁ (Fin d → ℝ) M μ k hk
      U hU univ isOpen_univ f hf L hL φ hφ.contDiffOn (fun _ _ _ _ => mem_univ _)).1
  refine ⟨U, J, hU, hg₀, hJ, fun g hg => ?_⟩
  have hLmul (t : G₁) : L t (b g.val.realElement) = p (g * t) := by
    change B (b g.val.realElement) * p t = _
    rw [hB]
    exact (pointMatrices_mul D C g.val t.val).symm
  have hgV : g ∈ V := Metric.ball_subset_closedBall (hB g ▸ hg)
  change ⟪y, P.action g.val⁻¹ (∫ t : G₁, φ (p t) • P.action t.val x ∂μ)⟫_ℂ = _
  rw [integral_smoothedInverseCoefficient D C μ P φ hφ.continuous hφc x y g]
  change (∫ t, f t * φ (p (g * t)) ∂μ) = ∫ t in k, f t * φ (L t (b g.val.realElement)) ∂μ
  simp_rw [hLmul]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have hz : φ (p (g * t)) = 0 := by
    by_contra hn
    have hmem : g * t ∈ tsupport (φ ∘ p) := subset_tsupport _ hn
    exact ht ⟨g⁻¹, inv_mem_inv.mpr hgV, g * t, hmem, inv_mul_cancel_left g t⟩
  rw [hz, mul_zero]

end Langlands.Shimura.KottwitzReal
