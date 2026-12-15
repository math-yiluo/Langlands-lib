import Langlands.Global.GeneralLinearResidualIntervalAlignedChart

/-! # A grouped extension on aligned interval charts -/
noncomputable section
open Complex Langlands.Analysis MeasureTheory Metric Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual

namespace HeightIntervalChart
variable {b : ℕ} (D : HeightIntervalChart b)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

/-- The product of all selected coordinate factors before cancellation. -/
def alignedDenominator (t : Fin D.k → ℤ) (P : Finset (Fin D.k × Fin D.k)) (s : Fin b → ℂ) : ℂ :=
  coordinateDifferenceProduct (D.alignedPairs t P 1) 1 s

theorem restrictBlocks_perturbed (x : D.Centre) (u w : E) (ζ z : ℂ) :
    D.restrictBlocks (D.lineParameter x u w ζ + z • D.blockDirection) =
      D.lineParameter x u w ζ + z • D.blockDirection := by
  funext j
  have h := congrFun (D.restrictBlocks_lineParameter x u w ζ) j
  simp only [restrictBlocks] at h
  simp only [restrictBlocks, Pi.add_apply, Pi.smul_apply, smul_eq_mul, blockDirection,
    Equiv.apply_symm_apply]
  linear_combination h

end HeightIntervalChart

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)
    {D : HeightIntervalChart b} {f : (Fin b → ℝ) → ℂ} {x : D.Centre}
    {u : IntervalCentreEuclideanSpace D.m D.d} {hu : ‖u‖ = 1} {l r : ℝ}
    {t : Fin D.k → ℤ} {P : Finset (Fin D.k × Fin D.k)} {U : Set (Fin b → ℂ)}
    {W : Finset (Equiv.Perm (Fin b))} {term : Equiv.Perm (Fin b) → (Fin b → ℂ) → ℂ}

/-- Individual bounds are needed only along the auxiliary discs in the interval plane. -/
def HasAlignedStripBounds (f : (Fin b → ℝ) → ℂ) (x : D.Centre) (hu : ‖u‖ = 1) (l r : ℝ)
    (t : Fin D.k → ℤ) (P : Finset (Fin D.k × Fin D.k)) (U : Set (Fin b → ℂ))
    (W : Finset (Equiv.Perm (Fin b))) (term : Equiv.Perm (Fin b) → (Fin b → ℂ) → ℂ) : Prop :=
  ∃ (i : Equiv.Perm (Fin b) → Fin C.l) (R B : ℝ) (N : ℕ), 0 < R ∧ 0 ≤ B ∧
    ∀ (w : (ℝ ∙ u)ᗮ) (ζ : ℂ), ζ.re ∈ Icc l r →
      ∀ z ∈ closedBall (0 : ℂ) ((D.alignedPairs t P 1).card * R),
      let s := D.lineParameter x u w ζ + z • D.blockDirection
      s ∈ U ∧ (D.alignedDenominator t P s ≠ 0 → ∃ c : Equiv.Perm (Fin b) → ℂ, ∀ j ∈ W,
        ‖c j‖ ≤ B * (1 + ‖unitLineCoordinates u hu (w, ζ.im)‖) ^ N ∧
        D.alignedDenominator t P s * D.alignedPoleProduct t P s * term j s =
          C.laplaceWeight f (i j) s * c j)

variable {C}

theorem HasAlignedStripBounds.exists_regular
    (h : C.HasAlignedStripBounds f x hu l r t P U W term)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (hD : D.MatchesRanks d)
    (hP : ∀ p ∈ P, p.1 ≠ p.2) (hU : IsOpen U)
    (hc : HasPermutationCancellation (D.alignedPairs t P 0) (D.alignedPairs t P 1) W term U) :
    ∃ G : (Fin b → ℂ) → ℂ, DifferentiableOn ℂ G (D.restrictBlocks ⁻¹' U) ∧ Measurable G ∧
      (∀ s ∈ U, D.restrictBlocks s = s → D.alignedDenominator t P s ≠ 0 →
        G s = D.alignedPoleProduct t P s * ∑ j ∈ W, term j s) ∧
      IsRegularIntervalStrip hu l r (fun w ζ => G (D.lineParameter x u w ζ)) := by
  have hdγ := D.differentiable_restrictBlocks
  obtain ⟨G, hG, hmG, hval⟩ := hc.exists_measurable_restriction hU (hU.preimage hdγ.continuous)
    hdγ.differentiableOn (fun _ hs => hs) (D.differentiable_alignedZeroProduct t P).differentiableOn
    (Q := D.alignedPoleProduct t P) (fun s _ => D.aligned_product_identity t P s)
  have hv (s) (hsU : s ∈ U) (he : D.restrictBlocks s = s) (hne : D.alignedDenominator t P s ≠ 0) :
      G s = D.alignedPoleProduct t P s * ∑ j ∈ W, term j s := by
    rw [← he] at hne hsU
    simpa only [he] using hval s hsU hne
  refine ⟨G, hG, hmG, hv, ?_⟩
  obtain ⟨i, R, B, N, hR, hB, hdisc⟩ := h
  let g := fun (w : (ℝ ∙ u)ᗮ) ζ => G (D.lineParameter x u w ζ)
  let K := closedBall (0 : ℂ) ((D.alignedPairs t P 1).card * R)
  have hk : IsCompact K := isCompact_closedBall _ _
  have hmem (w : (ℝ ∙ u)ᗮ) (ζ : ℂ) (hζ : ζ.re ∈ Icc l r) (z : ℂ) (hz : z ∈ K) :
      D.lineParameter x u w ζ + z • D.blockDirection ∈ D.restrictBlocks ⁻¹' U := by
    rw [mem_preimage, D.restrictBlocks_perturbed]
    exact (hdisc w ζ hζ z hz).1
  have hdg : ∀ᵐ w, DifferentiableOn ℂ (g w) (Icc l r ×ℂ univ) := by
    filter_upwards with w
    refine hG.comp (D.differentiable_lineParameter x u w).differentiableOn ?_
    intro ζ hζ
    simpa only [zero_smul, add_zero] using hmem w ζ hζ.1 0 (mem_closedBall_self (by positivity))
  have hmg : Measurable (Function.uncurry g) := hmG.comp (D.continuous_lineParameter x u).measurable
  suffices hExp : C.HasClearedLaplaceExpansion f W i (D.alignedPairs t P 1) x hu l r g from
    hExp.regular hf hs hD hdg hmg
  obtain ⟨A, hA, hfac⟩ := (D.alignedPairs_transverse t P hP 1).factor
  refine ⟨(fun z : ℂ => z • D.blockDirection) '' K, R, ‖A⁻¹‖ * B, N,
    hk.image (continuous_id.smul continuous_const), hR, by positivity, ?_⟩
  intro w ζ hζ
  let s := D.lineParameter x u w ζ
  obtain ⟨q, hq⟩ := hfac s
  refine ⟨fun z => G (s + z • D.blockDirection), q, by simp [g, s],
    hG.comp (show Differentiable ℂ (fun z : ℂ => s + z • D.blockDirection) by fun_prop).differentiableOn
      (hmem w ζ hζ), ?_⟩
  intro z hz hne
  let y := s + z • D.blockDirection
  have hey : D.restrictBlocks y = y := D.restrictBlocks_perturbed x u w ζ z
  have hprod : D.alignedDenominator t P y = A * ∏ j ∈ D.alignedPairs t P 1, (z - q j) := by
    unfold HeightIntervalChart.alignedDenominator
    exact (congrArg (coordinateDifferenceProduct _ 1) hey.symm).trans (hq z)
  have hreg : D.alignedDenominator t P y ≠ 0 := hprod.symm ▸ mul_ne_zero hA hne
  obtain ⟨hy, hcoef⟩ := hdisc w ζ hζ z hz
  obtain ⟨c, hbound⟩ := hcoef hreg
  refine ⟨fun _ => z • D.blockDirection, fun j => A⁻¹ * c j, fun j hj => ⟨⟨z, hz, rfl⟩, ?_⟩, ?_⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound j hj).1 (norm_nonneg _)
  · have he : (∏ j ∈ D.alignedPairs t P 1, (z - q j)) = A⁻¹ * D.alignedDenominator t P y := by
      rw [hprod, inv_mul_cancel_left₀ hA]
    change (∏ j ∈ D.alignedPairs t P 1, (z - q j)) * G y = _
    rw [he, hv y hy hey hreg, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hec : D.alignedDenominator t P y * D.alignedPoleProduct t P y * term j y =
        C.laplaceWeight f (i j) y * c j := (hbound j hj).2
    rw [mul_assoc A⁻¹, mul_assoc A⁻¹, hec, mul_left_comm]

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
