import Langlands.Geometry.Manifold.LinearLieGroup.ProductCoordinates
import Langlands.Shimura.Unitary.HarrisUnitarySmoothDifferential

/-! # Square-mean differentiation along Harris unitary tangent curves -/

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura

open Langlands.LinearLieGroup Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {Δ : Subgroup (HarrisUnitaryGroup n I d)}
  (L : HarrisUnitaryQuotientL2 n I d Δ)

local notation "Mat" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "LieModel" => HarrisUnitaryLieModel n I d
local notation "Smooth" => harrisUnitarySmoothQuotient n I d Δ
local notation "SquareIntegrable" => Lp ℂ 2 L.measure

local instance squareMeanSmoothAddCommGroup :
    AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _

variable (π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆
  Module.End ℂ (harrisUnitarySmoothQuotient n I d Δ))

/-- In exponential coordinates, the derivative of the orbit of a smooth vector sends
a real model tangent to the square-integrable class of its Lie action on the vector. -/
def harrisUnitaryExponentialDerivative (f : Smooth) :
    HarrisUnitaryLieModel n I d →L[ℝ] Lp ℂ 2 L.measure := by
  let D : Mat →ₗ[ℂ] SquareIntegrable :=
    { toFun := fun Y => L.smoothEmbedding (π (HarrisUnitaryLieAlgebra.mk Y) f)
      map_add' := fun Y Z => by
        change L.smoothEmbedding (π (HarrisUnitaryLieAlgebra.mk Y +
          HarrisUnitaryLieAlgebra.mk Z) f) = _
        simp only [map_add, LinearMap.add_apply]
      map_smul' := fun c Y => by
        change L.smoothEmbedding (π (c • HarrisUnitaryLieAlgebra.mk Y) f) = _
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  exact ((D.restrictScalars ℝ).comp (LieModel : Submodule ℝ Mat).subtype).toContinuousLinearMap

variable [CompactSpace (LeftQuotient Δ)]
  (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)

include hπ

private theorem hasDerivAt_rightAction_exp_line (f : Smooth) (Y : LieModel) (s : ℝ) :
    HasDerivAt (fun t : ℝ =>
      L.rightAction (harrisUnitaryExp n I d (t • Y)) (L.smoothEmbedding f))
      (L.rightAction (harrisUnitaryExp n I d (s • Y))
        (harrisUnitaryExponentialDerivative L π f Y)) s := by
  let X := HarrisUnitaryLieAlgebra.mk Y.val
  have hX : X ∈ harrisUnitaryRealForm n I d := by
    change Y.val + harrisArchimedeanInvolution n I d Y.val = 0
    rw [mem_harrisUnitaryLieModel_iff.mp Y.property, add_neg_cancel]
  let orbit (t : ℝ) :=
    L.rightAction (harrisUnitaryExp n I d (t • Y)) (L.smoothEmbedding f)
  let D := harrisUnitaryExponentialDerivative L π f
  have h0 : HasDerivAt orbit (D Y) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h := tendsto_rightAction_slope hπ hX L f
    simp only [orbit, zero_add, zero_smul, harrisUnitaryExp_zero, map_one, one_apply_eq_self,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_inv]
    exact h
  let T := (L.rightAction (harrisUnitaryExp n I d (s • Y))).restrictScalars ℝ
  rw [← sub_self s] at h0
  have h := T.hasFDerivAt.comp_hasDerivAt s (h0.comp_sub_const s s)
  have he : T ∘ (fun t => orbit (t - s)) = orbit := by
    funext t
    change L.rightAction (harrisUnitaryExp n I d (s • Y))
        (L.rightAction (harrisUnitaryExp n I d ((t - s) • Y)) (L.smoothEmbedding f)) = orbit t
    rw [← mul_apply_eq_comp, ← map_mul]
    have hmul : harrisUnitaryExp n I d ((s + (t - s)) • Y) =
        harrisUnitaryExp n I d (s • Y) * harrisUnitaryExp n I d ((t - s) • Y) :=
      (isExpLieAlgebra_of_isClosed (HarrisUnitaryGroup n I d)
        (isClosed_harrisUnitaryGroup n I d)).expG_add_smul Y s (t - s)
    rw [← hmul, show s + (t - s) = t by ring]
  rw [he] at h
  exact h

/-- The orbit map of a smooth vector in a compact Harris quotient has a Fréchet derivative
at the origin in real exponential coordinates. -/
theorem hasFDerivAt_harrisUnitaryExp_rightAction (f : Smooth) :
    HasFDerivAt (fun Y : LieModel =>
      L.rightAction (harrisUnitaryExp n I d Y) (L.smoothEmbedding f))
      (harrisUnitaryExponentialDerivative L π f) 0 := by
  let : SeminormedAddCommGroup (LieModel →L[ℝ] SquareIntegrable) :=
    ContinuousLinearMap.toSeminormedAddCommGroup
  let D := harrisUnitaryExponentialDerivative L π f
  let P (Y : LieModel) : LieModel →L[ℝ] SquareIntegrable :=
    ((L.rightAction (harrisUnitaryExp n I d Y)).restrictScalars ℝ).comp D
  have hP : Continuous P := by
    refine continuous_clm_apply.mpr fun Z => ?_
    exact (L.orbit_continuous (D Z)).comp
      (isExpLieAlgebra_of_isClosed (HarrisUnitaryGroup n I d)
        (isClosed_harrisUnitaryGroup n I d)).continuous_expG
  have hP0 : P 0 = D := by
    apply ContinuousLinearMap.ext
    intro Z
    change L.rightAction (harrisUnitaryExp n I d 0) (D Z) = D Z
    rw [harrisUnitaryExp_zero, map_one, one_apply_eq_self]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hNorm : Continuous (fun Y => ‖P Y - D‖) := (hP.sub continuous_const).norm
  have hNorm0 : ‖P 0 - D‖ ∈ Iio ε := by
    simpa only [mem_Iio, hP0, sub_self, norm_zero] using hε
  have hNear : ∀ᶠ Y in 𝓝 (0 : LieModel), ‖P Y - D‖ ∈ Iio ε :=
    hNorm.continuousAt.eventually (isOpen_Iio.mem_nhds hNorm0)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hNear
  filter_upwards [Metric.ball_mem_nhds (0 : LieModel) hδ] with Y hY
  let g (t : ℝ) :=
    L.rightAction (harrisUnitaryExp n I d (t • Y)) (L.smoothEmbedding f) - t • D Y
  let g' (t : ℝ) := (P (t • Y) - D) Y
  have hDeriv (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt g (g' t) (Icc 0 1) t := by
    change HasDerivWithinAt
      ((fun s : ℝ => L.rightAction (harrisUnitaryExp n I d (s • Y)) (L.smoothEmbedding f)) -
        fun s => s • D Y)
      (L.rightAction (harrisUnitaryExp n I d (t • Y)) (D Y) - D Y) (Icc 0 1) t
    simpa only [one_smul] using
      ((hasDerivAt_rightAction_exp_line L π hπ f Y t).sub
        ((hasDerivAt_id' t).smul_const (D Y))).hasDerivWithinAt (s := Icc 0 1)
  have hBound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖g' t‖ ≤ ε * ‖Y‖ := by
    have htY : t • Y ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg Y) ((abs_of_nonneg ht.1).trans_le ht.2.le)).trans_lt
        (by simpa only [Metric.mem_ball, dist_zero_right] using hY)
    have hPY : ‖P (t • Y) - D‖ ≤ ε := (show ‖P (t • Y) - D‖ < ε from hball htY).le
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hPY (norm_nonneg Y))
  simp only [zero_add]
  rw [sub_right_comm]
  simpa only [g, zero_smul, one_smul, sub_zero, D] using
    norm_image_sub_le_of_norm_deriv_le_segment_01' hDeriv hBound

set_option maxHeartbeats 400000 in
/-- The regular action on a smooth vector has a derivative in the square mean along
every Harris unitary tangent curve, given by the square-integrable class of the Lie derivative. -/
theorem hasDerivAt_harrisUnitary_rightAction {γ : ℝ → HarrisUnitaryGroup n I d}
    {X : HarrisUnitaryLieAlgebra n I} (hγ : IsHarrisUnitaryTangent γ X) (f : Smooth) :
    HasDerivAt (fun t => L.rightAction (γ t) (L.smoothEmbedding f))
      (L.smoothEmbedding (π X f)) 0 := by
  let hG := isExpLieAlgebra_of_isClosed (HarrisUnitaryGroup n I d)
    (isClosed_harrisUnitaryGroup n I d)
  let Y : LieModel := ⟨X.matrices, hγ.mem_lieModel⟩
  let z (t : ℝ) : LieModel :=
    subspaceProj LieModel ((expPartialHomeomorph Mat).symm (harrisUnitaryMatrix (γ t)))
  have hm0 : harrisUnitaryMatrix (γ 0) = (1 : Mat) := by rw [hγ.1]; rfl
  have hz0 : z 0 = 0 := by
    simp only [z, hm0, expPartialHomeomorph_symm_one, map_zero]
  have hlog :=
    (hasFDerivAt_expSymm_one (𝔸 := Mat)).comp_hasDerivAt_of_eq 0 hγ.hasDerivAt_matrix hm0.symm
  have hz : HasDerivAt z Y 0 := by
    rw [← subspaceProj_coe LieModel Y]
    exact (subspaceProj LieModel).hasFDerivAt.comp_hasDerivAt 0 hlog
  have hd :=
    (hasFDerivAt_harrisUnitaryExp_rightAction L π hπ f).comp_hasDerivAt_of_eq 0 hz hz0.symm
  have hone : hG.nhdOne ∈ 𝓝 (harrisUnitaryMatrix (γ 0)) := by
    rw [hm0]
    exact hG.isOpen_nhdOne.mem_nhds hG.one_mem_nhdOne
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hγ.hasDerivAt_matrix.continuousAt.eventually hone] with t ht
  have he : harrisUnitaryExp n I d (z t) = γ t := by
    apply Subtype.ext
    apply Units.ext
    change harrisUnitaryMatrix (harrisUnitaryExp n I d (z t)) = harrisUnitaryMatrix (γ t)
    rw [harrisUnitaryMatrix_exp]
    change NormedSpace.exp
      (↑(subspaceProj LieModel ((expPartialHomeomorph Mat).symm (harrisUnitaryMatrix (γ t)))) : Mat) =
        harrisUnitaryMatrix (γ t)
    rw [subspaceProj_of_mem (hG.symm_mem_lie ht)]
    exact hG.exp_symm ht
  change L.rightAction (γ t) (L.smoothEmbedding f) =
    L.rightAction (harrisUnitaryExp n I d (z t)) (L.smoothEmbedding f)
  rw [he]

end Langlands.Shimura
