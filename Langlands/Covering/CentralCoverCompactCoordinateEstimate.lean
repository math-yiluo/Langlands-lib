import Langlands.Covering.CentralCoverEnvelopingAction
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Compact coordinate estimates on a finite central covering -/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Filter Metric Set
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Geometry.Manifold NumberField

section CoordinateBounds

variable {B W G : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [Group G] [TopologicalSpace G] [ChartedSpace W G] [LieGroup 𝓘(ℝ, W) ∞ G]

local notation "IB" => 𝓘(ℝ, B)
local notation "IG" => 𝓘(ℝ, W)

private theorem continuous_norm_conjugatedCoordinateDerivative (ψ : B → G)
    (hψ : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, W) ∞ ψ) :
    Continuous (fun p : G × B =>
      ‖(show B →L[ℝ] W from
        mfderiv IB IG (fun y => p.1⁻¹ * (ψ p.2)⁻¹ * ψ y * p.1) p.2)‖) := by
  suffices h : Continuous (fun p : G × B =>
    show B →L[ℝ] W from
      mfderiv IB IG (fun y => p.1⁻¹ * (ψ p.2)⁻¹ * ψ y * p.1) p.2) from h.norm
  let H (p : G × B) (y : B) := p.1⁻¹ * (ψ p.2)⁻¹ * ψ y * p.1
  have hH : ContMDiff (ModelWithCorners.prod (ModelWithCorners.prod IG IB) IB) IG ∞
      (Function.uncurry H) :=
    (((contMDiff_fst.comp contMDiff_fst).inv.mul
      (hψ.comp (contMDiff_snd.comp contMDiff_fst)).inv).mul
      (hψ.comp contMDiff_snd)).mul (contMDiff_fst.comp contMDiff_fst)
  have hH₁ (p : G × B) : H p p.2 = 1 := by simp [H]
  apply continuous_iff_continuousAt.mpr
  intro p
  have hp := (hH (p, p.2)).mfderiv H Prod.snd
    (contMDiffAt_snd : ContMDiffAt (ModelWithCorners.prod IG IB) IB ∞ Prod.snd p)
    (m := ∞) (by simp)
  have heq :
      inTangentCoordinates IB IG Prod.snd (fun z => H z z.2)
        (fun z => mfderiv IB IG (H z) z.2) p =
          (fun q : G × B => show B →L[ℝ] W from mfderiv IB IG (H q) q.2) := by
    funext q
    rw [inTangentCoordinates_eq _ _ _ (by simp) (by simp [hH₁])]
    simp only [tangentBundleCore_coordChange_model_space, hH₁, ContinuousLinearMap.comp_id]
    let Lq : B →L[ℝ] W := mfderiv IB IG (H q) q.2
    change ((tangentBundleCore IG G).coordChange (achart W 1) (achart W 1) 1).comp Lq = Lq
    ext y
    exact (tangentBundleCore IG G).coordChange_self (achart W 1) 1 (mem_achart_source W 1) (Lq y)
  simpa only [heq] using hp.continuousAt

end CoordinateBounds

private theorem opNorm_le_basisCoordinates {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (A : W →L[ℝ] ℂ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ j, ‖A (Module.finBasis ℝ W j)‖ ≤ M) :
    ‖A‖ ≤ (∑ j, ‖((Module.finBasis ℝ W).coord j).toContinuousLinearMap‖) * M := by
  let b := Module.finBasis ℝ W
  let c (j : Fin (Module.finrank ℝ W)) := (b.coord j).toContinuousLinearMap
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) hM)
  intro v
  calc
    ‖A v‖ = ‖∑ j, c j v • A (b j)‖ := by
      simpa only [map_sum, map_smul, c, LinearMap.coe_toContinuousLinearMap',
        Module.Basis.coord_apply] using congrArg (fun y => ‖A y‖) (b.sum_repr v).symm
    _ ≤ ∑ j, ‖c j v • A (b j)‖ := norm_sum_le _ _
    _ ≤ ∑ j, (‖c j‖ * ‖v‖) * M := Finset.sum_le_sum fun j _ => by
      rw [norm_smul]
      exact mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (h j) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (∑ j, ‖c j‖) * M * ‖v‖ := by rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

section CoverEstimate

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G}
  {d : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hG)

local notation "W" => smoothModel F d
local notation "IG" => 𝓘(ℝ, W)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "G∞" => InfiniteAdelicGroupPoints F G

/-- The complex enveloping generator of a real archimedean tangent direction. -/
def coverDirectionalEnveloping (X : W) : AdelicEnvelopingAlgebra F G hG :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hG
  letI := smoothLieGroup F G hG
  letI : LieGroup IG (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] (X : GroupLieAlgebra IG G∞))

variable {B : Type w} [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]

/-- On a compact coordinate ball, the oscillation of a smooth covering function along
a continuous lift of a smooth archimedean map is bounded by the coordinate distance
times a uniform bound on finitely many archimedean derivatives. -/
def CoverCompactCoordinateEstimateStatement (ψ : B → G∞) (ψlift : B → E) : Prop :=
  have := ‹FiniteDimensional ℝ B›
  have := ‹IsTopologicalGroup E›
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := smoothChartedSpace F G hG
  IsFiniteCentralCovering π → Continuous ψlift →
    (∀ y, π (ψlift y) = ofInfinite F G (ψ y)) → ContMDiff 𝓘(ℝ, B) IG ∞ ψ →
    ∀ K : Set E, IsCompact K → ∀ r : ℝ, 0 ≤ r →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ K, ∀ v ∈ closedBall (0 : B) r, ∀ x : E,
      ∀ (f : E → ℂ) (hf : IsSmoothFunction π f), ∀ M : ℝ, 0 ≤ M →
        (∀ z ∈ closedBall (0 : B) r, ∀ j,
          ‖coverEnvelopingValue hcalc hf (coverDirectionalEnveloping hG
            (Module.finBasis ℝ W j)) (x * ψlift z * k)‖ ≤ M) →
        ‖f (x * ψlift v * k) - f (x * ψlift 0 * k)‖ ≤ C * ‖v‖ * M

theorem coverCompactCoordinateEstimate (ψ : B → G∞) (ψlift : B → E) :
    CoverCompactCoordinateEstimateStatement hG hcalc (π := π) ψ ψlift := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hG
  let := smoothLieGroup F G hG
  let : LieGroup IG (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  intro hπ hcont hLift hψ K hK r hr
  let b := Module.finBasis ℝ W
  let V := ∑ j, ‖(b.coord j).toContinuousLinearMap‖
  have hV : 0 ≤ V :=
    Finset.sum_nonneg fun j _ => norm_nonneg ((b.coord j).toContinuousLinearMap)
  let L (p : G∞ × B) : B →L[ℝ] W :=
    mfderiv 𝓘(ℝ, B) IG (fun y => p.1⁻¹ * (ψ p.2)⁻¹ * ψ y * p.1) p.2
  have hL : Continuous fun p => ‖L p‖ := continuous_norm_conjugatedCoordinateDerivative ψ hψ
  let Kinf := (fun k => infinite F G (π k)) '' K
  have hKinf : IsCompact Kinf :=
    hK.image ((infinite F G).continuous.comp hπ.isCoveringMap.continuous)
  let S := closedBall (0 : B) r
  obtain ⟨D, hD⟩ := ((hKinf.prod (isCompact_closedBall (0 : B) r)).image hL).bddAbove
  let C := max 0 D
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨C * V, mul_nonneg hC hV, fun k hk v hv x f hf M hM hbound => ?_⟩
  obtain ⟨U, hU, hfixed⟩ := hf.2.2
  let kinf := infinite F G (π k)
  let f₀ (y : B) : ℂ := f (x * ψlift y * k)
  have hd (z : B) (hz : z ∈ S) :
      DifferentiableAt ℝ f₀ z ∧ ‖fderiv ℝ f₀ z‖ ≤ C * V * M := by
    let e := x * ψlift z * k
    obtain ⟨a, ha⟩ := hf.2.1 e
    let p (y : B) := kinf⁻¹ * (ψ z)⁻¹ * ψ y * kinf
    let δ (y : B) : E := e⁻¹ * (x * ψlift y * k)
    let A : W →L[ℝ] ℂ := mvfderiv IG (fun y => a.val y) 1
    have hδ : Tendsto δ (𝓝 z) (𝓝 1) :=
      (continuous_const.mul ((continuous_const.mul hcont).mul continuous_const)).tendsto'
        z 1 (inv_mul_cancel e)
    have heq : f₀ =ᶠ[𝓝 z] a.val ∘ p := by
      filter_upwards [hδ (ha.eventually_apply_infinite hπ hU hfixed)] with y hy
      change f (e * δ y) = a.val (infinite F G (π (δ y))) at hy
      have hleft : e * δ y = x * ψlift y * k := by simp [δ]
      have hright : infinite F G (π (δ y)) = p y := by
        simp only [δ, e, p, kinf, map_mul, map_inv, hLift, infinite_ofInfinite]
        group
      simpa only [hleft, hright, f₀, Function.comp_apply] using hy
    have haSmooth : ContMDiff IG IC ∞ a.val :=
      (isPlotSmooth_iff_contMDiff F G hG a.val).mp a.property
    have hp : ContMDiff 𝓘(ℝ, B) IG ∞ p := (contMDiff_const.mul hψ).mul contMDiff_const
    have hp₁ : p z = 1 := by simp [p]
    refine ⟨heq.differentiableAt_iff.mpr
      ((haSmooth.comp hp).contDiff.differentiable (by simp)).differentiableAt, ?_⟩
    have hder : fderiv ℝ f₀ z = A.comp (L (kinf, z)) := by
      refine ContinuousLinearMap.ext fun y => ?_
      rw [heq.fderiv_eq]
      change (fderiv ℝ (a.val ∘ p) z ∘L
        (NormedSpace.fromTangentSpace (𝕜 := ℝ) z : TangentSpace 𝓘(ℝ, B) z →L[ℝ] B)) y = _
      rw [← mvfderiv_eq_fderiv,
        mvfderiv_comp z (haSmooth.mdifferentiableAt (by simp)) (hp.mdifferentiableAt (by simp))]
      change (mvfderiv IG a.val (p z) : W →L[ℝ] ℂ).comp (L (kinf, z)) y = _
      rw [hp₁]
    have haB : ‖A‖ ≤ V * M := by
      apply opNorm_le_basisCoordinates A hM
      intro j
      have hj := hbound z hz j
      rw [coverEnvelopingValue_of_slice hcalc hπ hf _ ha, coverDirectionalEnveloping,
        plotSmoothEnvelopingAction_real_generator, plotSmoothDifferential_apply] at hj
      simp only [one_mul] at hj
      exact hj
    have hLB : ‖L (kinf, z)‖ ≤ C :=
      (hD ⟨(kinf, z), ⟨⟨k, hk, rfl⟩, hz⟩, rfl⟩).trans (le_max_right _ _)
    calc
      ‖fderiv ℝ f₀ z‖ ≤ ‖A‖ * ‖L (kinf, z)‖ := by
        rw [hder]
        exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (V * M) * C := mul_le_mul haB hLB (norm_nonneg (L (kinf, z))) (mul_nonneg hV hM)
      _ = C * V * M := by ring
  have h₀ : (0 : B) ∈ S := mem_closedBall_self hr
  have h := (convex_closedBall (0 : B) r).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hd z hz).1) (fun z hz => (hd z hz).2) h₀ hv
  rw [sub_zero, mul_right_comm (C * V) M ‖v‖] at h
  exact h

end CoverEstimate

end Langlands.Covering.CentralCover
