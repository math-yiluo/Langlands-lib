import Langlands.Representation.Archimedean.CoverMinimalIntegratedAction
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! # Finite-dimensional compression of the integrated compact action -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean MeasureTheory Set Filter
open scoped _root_.Topology

private theorem eventually_norm_sub_one_lt {L X W : Type*} [TopologicalSpace L] [One L]
    [TopologicalSpace X] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    (B : X → L → W →L[ℂ] W)
    (hB : ∀ v, Continuous (fun x : L × X => B x.2 x.1 v))
    (hOne : ∀ ν, B ν 1 = 1) {Q : Set X} (hQ : IsCompact Q) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in 𝓝 (1 : L), ∀ ν ∈ Q, ‖B ν g - 1‖ < ε := by
  have hop : Continuous (fun x : L × X => B x.2 x.1) := continuous_clm_apply.mpr hB
  have hnorm : Continuous (fun x : L × X => ‖B x.2 x.1 - 1‖) :=
    (hop.sub continuous_const).norm
  apply hQ.eventually_forall_of_forall_eventually
  intro ν _
  apply hnorm.continuousAt.eventually_lt continuousAt_const
  simpa only [hOne, sub_self, norm_zero] using hε

private theorem opNorm_sub_one_le_of_integral {L W : Type*} [MeasurableSpace L]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {μ : Measure L} {b : L → ℂ} (hb : Integrable b μ)
    (hbint : ∫ g, b g ∂μ = 1) (hbn : ∫ g, ‖b g‖ ∂μ = 1)
    (B : L → W →L[ℂ] W) (C : W →L[ℂ] W)
    (hBint : ∀ v, Integrable (fun g => b g • B g v) μ)
    (hC : ∀ v, C v = ∫ g, b g • B g v ∂μ)
    {ε : ℝ} (hε : 0 ≤ ε) (hB : ∀ g, b g ≠ 0 → ‖B g - 1‖ ≤ ε) :
    ‖C - 1‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro v
  have heq : (C - 1) v = ∫ g, b g • ((B g - 1) v) ∂μ := by
    simp only [sub_apply, one_apply_eq_self, hC, smul_sub,
      integral_sub (hBint v) (hb.smul_const v), integral_smul_const, hbint, one_smul]
  rw [heq]
  calc
    _ ≤ ∫ g, ‖b g‖ * (ε * ‖v‖) ∂μ := by
      apply norm_integral_le_of_norm_le (hb.norm.mul_const _)
      refine Eventually.of_forall fun g => ?_
      rw [norm_smul]
      by_cases hg : b g = 0
      · simp [hg]
      · exact mul_le_mul_of_nonneg_left
          (((B g - 1).le_opNorm v).trans
            (mul_le_mul_of_nonneg_right (hB g hg) (norm_nonneg v))) (norm_nonneg _)
    _ = _ := by rw [integral_mul_const, hbn, one_mul]

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p) (hP : IsMinimalParabolicPair P)

local notation "K" => R.coverMaximalCompact p
local notation "A" => P.coverMinimalCompactAction p hp hP

include hp in
private theorem compressedActionCompact : CompactSpace K :=
  isCompact_iff_compactSpace.mp (hp.isProperMap.isCompact_preimage R.isCompact_maximalCompact)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

variable (proj : C(R.coverMaximalCompact p, V) →L[ℂ] C(R.coverMaximalCompact p, V))

local notation "F" => LinearMap.range (ContinuousLinearMap.toLinearMap proj)

variable [CompleteSpace V]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsFiniteMeasureOnCompacts μ]
  (b : C(E, ℂ)) (hb : HasCompactSupport b)

/-- Compress the integrated action by applying the projection after acting on
a vector in its range. -/
def coverMinimalCompressedAction (ν : P.ComplexDual) : F →L[ℂ] F :=
  proj.rangeRestrict.comp
    ((P.coverMinimalIntegratedAction p hp hP μ b hb ν).comp (Submodule.subtypeL F))

local notation "T" => P.coverMinimalCompressedAction p hp hP proj μ b hb

private def compressedGroupAction (ν : P.ComplexDual) (g : E) : F →L[ℂ] F :=
  proj.rangeRestrict.comp ((A ν g).comp (Submodule.subtypeL F))

local notation "B" => compressedGroupAction P p hp hP proj

omit [CompleteSpace V] [MeasurableSpace E] [BorelSpace E] in
private theorem continuous_compressedGroupAction_apply (v : F) :
    letI : CompactSpace K := compressedActionCompact (R := R) p hp
    Continuous (fun x : E × P.ComplexDual => B x.2 x.1 v) := by
  let := compressedActionCompact (R := R) p hp
  have h : Continuous (fun x : E × P.ComplexDual => (x.2, x.1, (v : C(K, V)))) :=
    continuous_snd.prodMk (continuous_fst.prodMk continuous_const)
  have hA : Continuous (fun x : P.ComplexDual × E × C(K, V) => A x.1 x.2.1 x.2.2) :=
    P.continuous_coverMinimalCompactAction p hp hP
  have hAv := hA.comp h
  have hr := proj.rangeRestrict.continuous
  change Continuous (fun x : E × P.ComplexDual => proj.rangeRestrict (A x.2 x.1 v.val))
  simpa only [Function.comp_def] using hr.comp hAv

omit [CompleteSpace V] [MeasurableSpace E] [BorelSpace E] in
private theorem compressedGroupAction_one (hD : ∀ f, proj (proj f) = proj f) (ν : P.ComplexDual) :
    B ν 1 = 1 := by
  ext1 v
  apply Subtype.ext
  change proj (A ν 1 v.val) = v.val
  rw [map_one, one_apply_eq_self]
  obtain ⟨f, hf⟩ := v.property
  change proj f = v.val at hf
  rw [← hf, hD]

section Holomorphy

variable [MeasurableMul E] [μ.IsMulLeftInvariant]

/-- The compressed integrated action on each vector is entire. -/
theorem differentiable_coverMinimalCompressedAction_apply (v : F) :
    letI : CompactSpace K := compressedActionCompact (R := R) p hp
    Differentiable ℂ (fun ν => T ν v) := by
  let := compressedActionCompact (R := R) p hp
  have hr := proj.rangeRestrict.differentiable
  have hi := P.differentiable_coverMinimalIntegratedAction p hp hP μ b hb v.val
  change Differentiable ℂ (fun ν =>
    proj.rangeRestrict (P.coverMinimalIntegratedAction p hp hP μ b hb ν v.val))
  simpa only [Function.comp_def] using hr.comp hi

end Holomorphy

variable [FiniteDimensional ℂ (LinearMap.range (ContinuousLinearMap.toLinearMap proj))]

private theorem compressedAction_apply_eq_integral (ν : P.ComplexDual) (v : F) :
    letI : CompactSpace K := compressedActionCompact (R := R) p hp
    T ν v = ∫ g, b g • B ν g v ∂μ := by
  let := compressedActionCompact (R := R) p hp
  change proj.rangeRestrict (∫ g, b g • A ν g v.val ∂μ) = _
  rw [← proj.rangeRestrict.integral_comp_comm
    (P.integrable_coverMinimalCompactAction_smul p hp hP μ b hb ν v.val)]
  exact integral_congr_ae (Eventually.of_forall fun g => proj.rangeRestrict.map_smul (b g) _)

/-- On a compact parameter set, compression to the finite-dimensional range
of an idempotent is uniformly close to the identity for normalized tests
supported sufficiently close to the group identity. -/
theorem exists_coverMinimalCompressedAction_near_one
    (hD : ∀ f, proj (proj f) = proj f) {Q : Set P.ComplexDual} (hQ : IsCompact Q) :
    letI : CompactSpace K := compressedActionCompact (R := R) p hp
    ∃ S ∈ 𝓝 (1 : E), ∀ (b : C(E, ℂ)) (hb : HasCompactSupport b),
      tsupport b ⊆ S → (∫ g, b g ∂μ) = 1 → (∫ g, ‖b g‖ ∂μ) = 1 →
        ∀ ν ∈ Q, ‖P.coverMinimalCompressedAction p hp hP proj μ b hb ν - 1‖ < 1 := by
  let := compressedActionCompact (R := R) p hp
  have hsmall : ∀ᶠ g in 𝓝 (1 : E), ∀ ν ∈ Q, ‖B ν g - 1‖ < 1 / 2 :=
    eventually_norm_sub_one_lt B (continuous_compressedGroupAction_apply P p hp hP proj)
      (compressedGroupAction_one P p hp hP proj hD) hQ (by norm_num)
  refine ⟨{g | ∀ ν ∈ Q, ‖B ν g - 1‖ < 1 / 2}, hsmall, ?_⟩
  intro b hb hS hbint hbn ν hν
  have hint (v : F) : Integrable (fun g => b g • B ν g v) μ := by
    have hBv : Continuous (fun g : E => B ν g v) := by
      have h := continuous_compressedGroupAction_apply P p hp hP proj v
      have ht : Continuous (fun g : E => (g, ν)) := continuous_id.prodMk continuous_const
      simpa only [Function.comp_def] using h.comp ht
    exact (b.continuous.smul hBv).integrable_of_hasCompactSupport hb.smul_right
  have hbi := b.continuous.integrable_of_hasCompactSupport hb (μ := μ)
  have hnorm (g : E) (hg : b g ≠ 0) : ‖B ν g - 1‖ ≤ 1 / 2 :=
    (hS (subset_tsupport b hg) ν hν).le
  have hle := opNorm_sub_one_le_of_integral hbi hbint hbn (B ν)
    (P.coverMinimalCompressedAction p hp hP proj μ b hb ν) hint
    (compressedAction_apply_eq_integral P p hp hP proj μ b hb ν) (by norm_num) hnorm
  exact hle.trans_lt (by norm_num)

end Langlands.RealReductive.ParabolicPair
