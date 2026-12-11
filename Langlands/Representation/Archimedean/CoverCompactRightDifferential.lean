import Langlands.Representation.Archimedean.CoverCompactExponential
import Mathlib.Analysis.Calculus.MeanValue

/-! # The right differential on the covered maximal compact subgroup -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Filter Function Langlands.Analysis Multiplicative Set
open scoped _root_.Topology

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] (p : E →* G)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "K" => R.coverMaximalCompact p
local notation "𝔨" => R.compactLieAlgebra
local notation "γ" => R.compactOneParameter p

/-- The continuous linear map given by the coordinate forms of a compact
Lie algebra basis and the corresponding right derivatives at `k`. -/
def coverCompactRightDifferential {d : ℕ} (b : Module.Basis (Fin d) ℝ R.realKAlgebra)
    (du : Fin d → K → V) (k : K) : 𝔨 →L[ℝ] V :=
  ∑ i, (((b.coord i).comp R.compactLieAlgebraLinearEquiv.symm.toLinearMap).toContinuousLinearMap
    : 𝔨 →L[ℝ] ℝ).smulRight (du i k)

theorem coverCompactRightDifferential_apply {d : ℕ} (b : Module.Basis (Fin d) ℝ R.realKAlgebra)
    (du : Fin d → K → V) (k : K) (Y : 𝔨) :
    R.coverCompactRightDifferential p b du k Y =
      ∑ i, b.equivFun (R.compactLieAlgebraLinearEquiv.symm Y) i • du i k := by
  simp [coverCompactRightDifferential, Module.Basis.equivFun_apply]

variable [TopologicalSpace E]

/-- Continuous basis right derivatives give an operator-norm continuous
differential. -/
theorem continuous_coverCompactRightDifferential {d : ℕ}
    (b : Module.Basis (Fin d) ℝ R.realKAlgebra) (du : Fin d → K → V)
    (hdu : ∀ i, Continuous (du i)) :
    Continuous (R.coverCompactRightDifferential p b du) := by
  let c (i : Fin d) : 𝔨 →L[ℝ] ℝ :=
    ((b.coord i).comp R.compactLieAlgebraLinearEquiv.symm.toLinearMap).toContinuousLinearMap
  have : ContinuousAdd (𝔨 →L[ℝ] V) :=
    (ContinuousLinearMap.isTopologicalAddGroup (σ := RingHom.id ℝ)).toContinuousAdd
  exact continuous_finsetSum Finset.univ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ 𝔨 V (c i)).continuous.comp (hdu i)

variable [IsTopologicalGroup E]

private theorem hasDerivAt_coverCompactExp_smul (hp : IsFiniteCentralCover p)
    [CompactSpace (R.coverMaximalCompact p)] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ R.realKAlgebra) (u : C(K, V)) (du : Fin d → C(K, V))
    (hdu : ∀ i k, HasDerivAt (fun t : ℝ => u (k * γ (b i) (ofAdd t))) (du i k) 0)
    (k : K) (Y : 𝔨) (s : ℝ) :
    HasDerivAt (fun t : ℝ => u (k * R.coverCompactExp p (t • Y)))
      (R.coverCompactRightDifferential p b (fun i => du i)
        (k * R.coverCompactExp p (s • Y)) Y) s := by
  let kₛ := k * R.coverCompactExp p (s • Y)
  have h := R.hasDerivAt_coverCompactRightTranslate_basis p hp b
    (R.compactLieAlgebraLinearEquiv.symm Y) u du hdu
  have he := (ContinuousMap.evalCLM ℝ kₛ).hasFDerivAt.comp_hasDerivAt 0 h
  let f (t : ℝ) := u (kₛ * R.coverCompactExp p (t • Y))
  have hf : HasDerivAt f (R.coverCompactRightDifferential p b (fun i => du i) kₛ Y) 0 := by
    simpa only [f, comp_def, R.coverCompactExp_smul p hp,
      R.coverCompactRightDifferential_apply p, ContinuousMap.evalCLM_apply, map_sum,
      map_smul, compactRightTranslate_apply] using he
  have hs : HasDerivAt (fun t => f (t - s))
      (R.coverCompactRightDifferential p b (fun i => du i) kₛ Y) s := by
    simpa only [one_smul, comp_def, id_eq] using
      hf.scomp_of_eq s ((hasDerivAt_id s).sub_const s) (sub_self s).symm
  refine hs.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  apply congrArg u
  change k * R.coverCompactExp p (t • Y) =
    (k * R.coverCompactExp p (s • Y)) * R.coverCompactExp p ((t - s) • Y)
  rw [mul_assoc, ← R.coverCompactExp_add_smul p hp, add_sub_cancel]

/-- The continuous compact basis right derivatives determine the Fréchet
derivative at zero in the translated lifted exponential. -/
theorem hasFDerivAt_coverCompactExp (hp : IsFiniteCentralCover p)
    [CompactSpace (R.coverMaximalCompact p)] {d : ℕ}
    (b : Module.Basis (Fin d) ℝ R.realKAlgebra) (u : C(K, V)) (du : Fin d → C(K, V))
    (hdu : ∀ i k, HasDerivAt (fun t : ℝ => u (k * γ (b i) (ofAdd t))) (du i k) 0)
    (k : K) :
    HasFDerivAt (fun Y : 𝔨 => u (k * R.coverCompactExp p Y))
      (R.coverCompactRightDifferential p b (fun i => du i) k) 0 := by
  let D := R.coverCompactRightDifferential p b (fun i => du i)
  have hD := R.continuous_coverCompactRightDifferential p b (fun i => du i)
    (fun i => (du i).continuous)
  have hcont : Continuous (fun Y : 𝔨 => D (k * R.coverCompactExp p Y)) :=
    hD.comp (continuous_const.mul (R.continuous_coverCompactExp p hp))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := (Metric.continuousAt_iff
    (α := 𝔨) (β := 𝔨 →L[ℝ] V) (a := 0)).mp hcont.continuousAt ε hε
  have hbound {Z : 𝔨} (hZ : ‖Z‖ < δ) : ‖D (k * R.coverCompactExp p Z) - D k‖ < ε := by
    rw [← dist_eq_norm (D (k * R.coverCompactExp p Z)) (D k)]
    simpa only [R.coverCompactExp_zero p hp, mul_one] using
      hnear (x := Z) (by rwa [dist_zero_right])
  filter_upwards [Metric.ball_mem_nhds (0 : 𝔨) hδ] with Y hY
  let f (t : ℝ) := u (k * R.coverCompactExp p (t • Y)) - t • D k Y
  have hder (t : ℝ) :
      HasDerivAt f ((D (k * R.coverCompactExp p (t • Y)) - D k) Y) t := by
    simpa only [f, one_smul, sub_apply, id_eq] using
      (R.hasDerivAt_coverCompactExp_smul p hp b u du hdu k Y t).fun_sub
        ((hasDerivAt_id t).smul_const (D k Y))
  have hnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖(D (k * R.coverCompactExp p (t • Y)) - D k) Y‖ ≤ ε * ‖Y‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg Y)
    apply (hbound ?_).le
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg Y) ht.2).trans_lt
      (by simpa only [Metric.mem_ball, dist_zero_right] using hY)
  have hseg := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hder t).hasDerivWithinAt) hnorm (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)
  simpa only [f, zero_add, zero_smul, one_smul, sub_zero, norm_one, mul_one,
    sub_right_comm (u (k * R.coverCompactExp p Y))] using hseg

end Langlands.RealReductive.RealReductiveGroup
