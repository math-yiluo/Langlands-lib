import Langlands.Representation.Archimedean.CoverCompactRightDifferential
import Langlands.Representation.Archimedean.FiniteCoverTopology
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # Smoothness from compact right derivatives -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open Filter Function Multiplicative Set
open scoped ContDiff Manifold _root_.Topology

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  (hp : IsFiniteCentralCover p)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "K" => R.coverMaximalCompact p
local notation "𝔨" => R.compactLieAlgebra
local notation "J" => 𝓘(ℝ, R.compactLieAlgebra)
local notation "γ" => R.compactOneParameter p

/-- In a compact parametrization, the differential of division by the base
point followed by the identity chart gives the change of tangent coordinates. -/
def coverCompactRightCoordinateDifferential (ψ : 𝔨 → K) (x : 𝔨) : 𝔨 →L[ℝ] 𝔨 :=
  letI := R.coverCompactChartedSpace p hp
  fderiv ℝ (fun y : 𝔨 => extChartAt J (1 : K) ((ψ x)⁻¹ * ψ y)) x

private theorem contDiffAt_coverCompactDivisionChart {ψ : 𝔨 → K}
    (hψ : letI := R.coverCompactChartedSpace p hp; ContMDiff J J ∞ ψ) (x : 𝔨) :
    letI := R.coverCompactChartedSpace p hp
    ContDiffAt ℝ ∞ (fun xy : 𝔨 × 𝔨 => extChartAt J (1 : K) ((ψ xy.1)⁻¹ * ψ xy.2))
      (x, x) := by
  let := R.coverCompactChartedSpace p hp
  let := R.lieGroup_coverMaximalCompact p hp
  have hr : ContMDiffAt 𝓘(ℝ, 𝔨 × 𝔨) J ∞ (fun xy : 𝔨 × 𝔨 => (ψ xy.1)⁻¹ * ψ xy.2)
      (x, x) :=
    ((hψ.contMDiffAt.comp (x, x) contDiff_fst.contMDiff.contMDiffAt).inv).mul
      (hψ.contMDiffAt.comp (x, x) contDiff_snd.contMDiff.contMDiffAt)
  have hmem : (ψ x)⁻¹ * ψ x ∈ (chartAt 𝔨 (1 : K)).source := by
    rw [inv_mul_cancel]
    exact mem_chart_source _ _
  exact ((contMDiffAt_extChartAt' (I := J) (n := ∞) hmem).comp (x, x) hr).contDiffAt

/-- The change of tangent coordinates is smooth for a smooth compact
parametrization. -/
theorem contDiff_coverCompactRightCoordinateDifferential {ψ : 𝔨 → K}
    (hψ : letI := R.coverCompactChartedSpace p hp; ContMDiff J J ∞ ψ) :
    ContDiff ℝ ∞ (R.coverCompactRightCoordinateDifferential p hp ψ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact (R.contDiffAt_coverCompactDivisionChart p hp hψ x).fderiv contDiffAt_id (by simp)

private theorem hasFDerivAt_comp_of_coverCompactExp {ψ : 𝔨 → K}
    (hψ : letI := R.coverCompactChartedSpace p hp; ContMDiff J J ∞ ψ)
    (u : K → V) (D : K → 𝔨 →L[ℝ] V)
    (hu : ∀ k, HasFDerivAt (fun Y : 𝔨 => u (k * R.coverCompactExp p Y)) (D k) 0)
    (x : 𝔨) :
    HasFDerivAt (u ∘ ψ) ((D (ψ x)).comp (R.coverCompactRightCoordinateDifferential p hp ψ x)) x := by
  let := R.coverCompactChartedSpace p hp
  let e := extChartAt J (1 : K)
  let s (y : 𝔨) := e ((ψ x)⁻¹ * ψ y)
  have hs₀ : s x = 0 := by
    simpa only [s, e, inv_mul_cancel] using R.extChartAt_coverCompact_self p hp (1 : K)
  have hs : HasFDerivAt s (R.coverCompactRightCoordinateDifferential p hp ψ x) x := by
    have hpair : ContDiffAt ℝ ∞ (fun y : 𝔨 => (x, y)) x :=
      contDiffAt_const.prodMk contDiffAt_id
    have h := (R.contDiffAt_coverCompactDivisionChart p hp hψ x).comp x hpair
    exact (h.differentiableAt (by simp)).hasFDerivAt
  have he : e.symm =ᶠ[𝓝 (0 : 𝔨)] R.coverCompactExp p := by
    simpa only [e, one_mul] using R.eventuallyEq_extChartAt_symm_coverCompactExp p hp (1 : K)
  have htend : Tendsto s (𝓝 x) (𝓝 0) := by
    rw [← hs₀]
    exact hs.continuousAt
  have hmem : (ψ x)⁻¹ * ψ x ∈ e.source := by
    rw [inv_mul_cancel]
    exact mem_extChartAt_source _
  have hsource : ∀ᶠ y in 𝓝 x, (ψ x)⁻¹ * ψ y ∈ e.source :=
    (continuous_const.mul hψ.continuous).continuousAt.eventually_mem
      ((isOpen_extChartAt_source (I := J) (1 : K)).mem_nhds hmem)
  have heq : (fun y => u (ψ x * R.coverCompactExp p (s y))) =ᶠ[𝓝 x] u ∘ ψ := by
    filter_upwards [he.comp_tendsto htend, hsource] with y hy hys
    change e.symm (s y) = R.coverCompactExp p (s y) at hy
    change u (ψ x * R.coverCompactExp p (s y)) = u (ψ y)
    rw [← hy, e.left_inv hys, mul_inv_cancel_left]
  have h₀ : HasFDerivAt (fun Y : 𝔨 => u (ψ x * R.coverCompactExp p Y)) (D (ψ x)) (s x) :=
    hs₀.symm ▸ hu (ψ x)
  exact (h₀.comp x hs).congr_of_eventuallyEq heq.symm

private theorem contDiff_comp_coverCompact_of_derivativeFamily
    {ψ : 𝔨 → K} (hψ : letI := R.coverCompactChartedSpace p hp; ContMDiff J J ∞ ψ)
    (D : List R.realKAlgebra → K → V) (hDc : ∀ w, Continuous (D w))
    (hDd : ∀ X w k, HasDerivAt (fun t : ℝ => D w (k * γ X (ofAdd t))) (D (X :: w) k) 0)
    (w : List R.realKAlgebra) : ContDiff ℝ ∞ (D w ∘ ψ) := by
  let := R.coverCompactChartedSpace p hp
  let : CompactSpace K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  let b := Module.finBasis ℝ R.realKAlgebra
  let A := R.coverCompactRightCoordinateDifferential p hp ψ
  have hA := R.contDiff_coverCompactRightCoordinateDifferential p hp hψ
  rw [contDiff_infty]
  intro n
  induction n generalizing w with
  | zero =>
    exact contDiff_zero.mpr ((hDc w).comp hψ.continuous)
  | succ n ih =>
    let L := R.coverCompactRightDifferential p b (fun i => D (b i :: w))
    have hL : ContDiff ℝ n (L ∘ ψ) := by
      simp only [L, coverCompactRightDifferential, comp_def]
      apply ContDiff.sum
      intro i _
      exact contDiff_const.smulRight (ih (b i :: w))
    have hder (k : K) :
        HasFDerivAt (fun Y : 𝔨 => D w (k * R.coverCompactExp p Y)) (L k) 0 :=
      R.hasFDerivAt_coverCompactExp p hp b ⟨D w, hDc w⟩
        (fun i => ⟨D (b i :: w), hDc (b i :: w)⟩) (fun i => hDd (b i) w) k
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    exact ⟨fun x => (L (ψ x)).comp (A x), hL.clm_comp (hA.of_le (by simp)),
      R.hasFDerivAt_comp_of_coverCompactExp p hp hψ (D w) L hder⟩

/-- Existence and continuity of all compact right words imply smoothness in
the lifted compact Lie group charts. -/
theorem contMDiff_coverCompact_of_isSmoothAlong {u : K → V} (hu : IsSmoothAlong γ u) :
    letI := R.coverCompactChartedSpace p hp
    ContMDiff J 𝓘(ℝ, V) ∞ u := by
  let := R.coverCompactChartedSpace p hp
  let := R.lieGroup_coverMaximalCompact p hp
  obtain ⟨D, rfl, hDc, hDd⟩ := hu
  intro k
  apply (R.contMDiffAt_iff_coverCompactExp p hp k).mpr
  have hψ : ContMDiff J J ∞ (fun Y : 𝔨 => k * R.coverCompactExp p Y) :=
    contMDiff_const.mul (R.contMDiff_coverCompactExp p hp)
  exact (R.contDiff_comp_coverCompact_of_derivativeFamily p hp hψ D hDc hDd []).contDiffAt

/-- A compact right derivative of a smooth function is smooth. -/
theorem contMDiff_coverCompactRightDerivative {u : K → V}
    (hu : letI := R.coverCompactChartedSpace p hp; ContMDiff J 𝓘(ℝ, V) ∞ u)
    (X : R.realKAlgebra) :
    letI := R.coverCompactChartedSpace p hp
    ContMDiff J 𝓘(ℝ, V) ∞ (RealReductive.rightDerivative (γ X) u) := by
  let := R.coverCompactChartedSpace p hp
  let := R.lieGroup_coverMaximalCompact p hp
  intro k
  apply (R.contMDiffAt_iff_coverCompactExp p hp k).mpr
  let ψ (Y : 𝔨) := k * R.coverCompactExp p Y
  have hψ : ContMDiff J J ∞ ψ := contMDiff_const.mul (R.contMDiff_coverCompactExp p hp)
  let f (Y : 𝔨) (t : ℝ) := u (ψ Y * γ X (ofAdd t))
  have hf : ContDiff ℝ ∞ (uncurry f) := by
    have h₁ : ContMDiff 𝓘(ℝ, 𝔨 × ℝ) J ∞ (fun Yt : 𝔨 × ℝ => ψ Yt.1) :=
      hψ.comp contDiff_fst.contMDiff
    have h₂ : ContMDiff 𝓘(ℝ, 𝔨 × ℝ) J ∞ (fun Yt : 𝔨 × ℝ => γ X (ofAdd Yt.2)) :=
      (R.contMDiff_compactOneParameter p hp X).comp contDiff_snd.contMDiff
    exact (hu.comp (h₁.mul h₂)).contDiff
  have hD : ContDiff ℝ ∞ (fun Y : 𝔨 => fderiv ℝ (f Y) 0) := by
    apply contDiff_iff_contDiffAt.mpr
    intro Y
    exact (hf.contDiffAt (x := (Y, 0))).fderiv contDiffAt_const (by simp)
  exact ((ContinuousLinearMap.apply ℝ V (1 : ℝ)).contDiff.comp hD).contDiffAt

/-- In the lifted compact charts, smoothness is equivalent to the existence
and continuity of all right word derivatives. -/
theorem contMDiff_coverCompact_iff_isSmoothAlong {u : K → V} :
    letI := R.coverCompactChartedSpace p hp
    ContMDiff J 𝓘(ℝ, V) ∞ u ↔ IsSmoothAlong γ u := by
  let := R.coverCompactChartedSpace p hp
  let := R.lieGroup_coverMaximalCompact p hp
  refine ⟨?_, R.contMDiff_coverCompact_of_isSmoothAlong p hp⟩
  intro hu
  let D (w : List R.realKAlgebra) := iteratedRightDerivative γ w u
  have hD (w : List R.realKAlgebra) : ContMDiff J 𝓘(ℝ, V) ∞ (D w) := by
    induction w with
    | nil => exact hu
    | cons X w ih => exact R.contMDiff_coverCompactRightDerivative p hp ih X
  refine ⟨D, rfl, fun w => (hD w).continuous, fun X w k => ?_⟩
  have hcurve : ContDiff ℝ ∞ (fun t : ℝ => D w (k * γ X (ofAdd t))) :=
    ((hD w).comp (contMDiff_const.mul (R.contMDiff_compactOneParameter p hp X))).contDiff
  exact (hcurve.differentiable (by simp) 0).hasDerivAt

end Langlands.RealReductive.RealReductiveGroup
