import Langlands.Global.GeneralLinearResidualDatumClearedSum
import Langlands.Global.GeneralLinearResidualIntervalJointCancellation

/-! # A regular interval strip from permutation cancellation and coefficient growth -/
noncomputable section
open Complex Langlands.Analysis MeasureTheory Metric Set Submodule NumberField
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Langlands.Global.GeneralLinearResidual

variable {ι : Type*} {b : ℕ} {S : Finset (ι × ι)} {γ : (Fin b → ℂ) → ι → ℂ} {v : Fin b → ℂ}

/-- Along a fixed perturbation direction every selected coordinate difference
is affine with nonzero slope independent of the base point. -/
def HasTransverseCoordinateLine (S : Finset (ι × ι)) (γ : (Fin b → ℂ) → ι → ℂ)
    (v : Fin b → ℂ) : Prop :=
  ∃ a : ι × ι → ℂ, (∀ p ∈ S, a p ≠ 0) ∧ ∀ s z, ∀ p ∈ S,
    γ (s + z • v) p.1 - γ (s + z • v) p.2 = γ s p.1 - γ s p.2 + a p * z

theorem HasTransverseCoordinateLine.factor (h : HasTransverseCoordinateLine S γ v) :
    ∃ A : ℂ, A ≠ 0 ∧ ∀ s, ∃ q : ι × ι → ℂ, ∀ z : ℂ,
      coordinateDifferenceProduct S 1 (γ (s + z • v)) = A * ∏ p ∈ S, (z - q p) := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨∏ p ∈ S, a p, Finset.prod_ne_zero_iff.mpr ha, fun s =>
    ⟨fun p => (1 - (γ s p.1 - γ s p.2)) / a p, fun z => ?_⟩⟩
  rw [coordinateDifferenceProduct, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  rw [he s z p hp, mul_sub, mul_div_cancel₀ _ (ha p hp)]
  ring

variable [Fintype ι] [DecidableEq ι] {Z : Finset (ι × ι)} {W : Finset (Equiv.Perm ι)}
    {term : Equiv.Perm ι → (ι → ℂ) → ℂ} {U : Set (ι → ℂ)} {V : Set (Fin b → ℂ)}
    {Q T : (Fin b → ℂ) → ℂ}

theorem HasPermutationCancellation.exists_measurable_restriction
    (h : HasPermutationCancellation Z S W term U) (hU : IsOpen U) (hV : IsOpen V)
    (hγ : DifferentiableOn ℂ γ V) (hm : MapsTo γ V U) (hT : DifferentiableOn ℂ T V)
    (heq : ∀ s ∈ V, coordinateDifferenceProduct Z 0 (γ s) * Q s =
      coordinateDifferenceProduct S 1 (γ s) * T s) :
    ∃ G : (Fin b → ℂ) → ℂ, DifferentiableOn ℂ G V ∧ Measurable G ∧
      ∀ s ∈ V, coordinateDifferenceProduct S 1 (γ s) ≠ 0 →
        G s = Q s * ∑ w ∈ W, term w (γ s) := by
  classical
  obtain ⟨G, hG, hval⟩ := h.exists_restriction hU hγ hm hT heq
  have he : EqOn (V.piecewise G 0) G V := fun s hs => piecewise_eq_of_mem _ _ _ hs
  exact ⟨V.piecewise G 0, hG.congr he,
    hG.continuousOn.measurable_piecewise continuousOn_const hV.measurableSet,
    fun s hs hreg => (he hs).trans (hval s hs hreg)⟩

namespace DatumGramContour
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)
    {f : (Fin b → ℝ) → ℂ} {D : HeightIntervalChart b} {x : D.Centre}
    {u : IntervalCentreEuclideanSpace D.m D.d} {hu : ‖u‖ = 1} {l r : ℝ}

theorem exists_regular_regrouped_strip
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (hD : D.MatchesRanks d)
    (h : HasPermutationCancellation Z S W term U) (hU : IsOpen U) (hV : IsOpen V)
    (hγ : DifferentiableOn ℂ γ V) (hm : MapsTo γ V U) (hT : DifferentiableOn ℂ T V)
    (heq : ∀ s ∈ V, coordinateDifferenceProduct Z 0 (γ s) * Q s =
      coordinateDifferenceProduct S 1 (γ s) * T s)
    (hv : HasTransverseCoordinateLine S γ v)
    (i : Equiv.Perm ι → Fin C.l) (c : Equiv.Perm ι → (Fin b → ℂ) → ℂ)
    (hterm : ∀ s ∈ V, coordinateDifferenceProduct S 1 (γ s) ≠ 0 → ∀ j ∈ W,
      coordinateDifferenceProduct S 1 (γ s) * Q s * term j (γ s) = C.laplaceWeight f (i j) s * c j s)
    {R B : ℝ} {N : ℕ} (hR : 0 < R) (hB : 0 ≤ B)
    (hdisc : ∀ (w : (ℝ ∙ u)ᗮ) (ζ : ℂ), ζ.re ∈ Icc l r → ∀ z ∈ closedBall (0 : ℂ) (S.card * R),
      let s := D.lineParameter x u w ζ + z • v
      s ∈ V ∧ (coordinateDifferenceProduct S 1 (γ s) ≠ 0 → ∀ j ∈ W,
        ‖c j s‖ ≤ B * (1 + ‖unitLineCoordinates u hu (w, ζ.im)‖) ^ N)) :
    ∃ G : (Fin b → ℂ) → ℂ, DifferentiableOn ℂ G V ∧ Measurable G ∧
      (∀ s ∈ V, coordinateDifferenceProduct S 1 (γ s) ≠ 0 →
        G s = Q s * ∑ w ∈ W, term w (γ s)) ∧
      IsRegularIntervalStrip hu l r (fun w ζ => G (D.lineParameter x u w ζ)) := by
  obtain ⟨G, hG, hmeas, hval⟩ := h.exists_measurable_restriction hU hV hγ hm hT heq
  refine ⟨G, hG, hmeas, hval, ?_⟩
  let g := fun (w : (ℝ ∙ u)ᗮ) ζ => G (D.lineParameter x u w ζ)
  have hdg : ∀ᵐ w, DifferentiableOn ℂ (g w) (Icc l r ×ℂ univ) := by
    filter_upwards with w
    refine hG.comp (D.differentiable_lineParameter x u w).differentiableOn ?_
    intro ζ hζ
    simpa using (hdisc w ζ hζ.1 0 (mem_closedBall_self (by positivity))).1
  have hmg : Measurable (Function.uncurry g) := hmeas.comp (D.continuous_lineParameter x u).measurable
  suffices hc : C.HasClearedLaplaceExpansion f W i S x hu l r g from hc.regular hf hs hD hdg hmg
  obtain ⟨A, hA, hfac⟩ := hv.factor
  let K := closedBall (0 : ℂ) (S.card * R)
  have hk : IsCompact K := isCompact_closedBall _ _
  refine ⟨(fun z : ℂ => z • v) '' K, R, ‖A⁻¹‖ * B, N,
    hk.image (continuous_id.smul continuous_const), hR, by positivity, ?_⟩
  intro w ζ hζ
  let s := D.lineParameter x u w ζ
  obtain ⟨q, hq⟩ := hfac s
  refine ⟨fun z => G (s + z • v), q, by simp [g, s],
    hG.comp (show Differentiable ℂ (fun z : ℂ => s + z • v) by fun_prop).differentiableOn
      (fun z hz => (hdisc w ζ hζ z hz).1), ?_⟩
  intro z hz hne
  let t := s + z • v
  have hreg : coordinateDifferenceProduct S 1 (γ t) ≠ 0 := by
    rw [show t = s + z • v from rfl, hq]
    exact mul_ne_zero hA hne
  obtain ⟨ht, hbound⟩ := hdisc w ζ hζ z hz
  refine ⟨fun _ => z • v, fun j => A⁻¹ * c j t, fun j hj => ⟨⟨z, hz, rfl⟩, ?_⟩, ?_⟩
  · rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbound hreg j hj) (norm_nonneg _)
  · have he : (∏ p ∈ S, (z - q p)) = A⁻¹ * coordinateDifferenceProduct S 1 (γ t) := by
      rw [show t = s + z • v from rfl, hq, inv_mul_cancel_left₀ hA]
    change (∏ p ∈ S, (z - q p)) * G t = _
    rw [he, hval t ht hreg, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    change A⁻¹ * coordinateDifferenceProduct S 1 (γ t) * Q t * term j (γ t) =
      C.laplaceWeight f (i j) t * (A⁻¹ * c j t)
    rw [mul_assoc A⁻¹, mul_assoc A⁻¹, hterm t ht hreg j hj, mul_left_comm]

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
