import Langlands.Analysis.LogarithmicJointReconstruction
import Langlands.Analysis.MvPolynomialEvaluationBound

/-! # Growth of normally convergent logarithmic polynomial expansions -/

noncomputable section

open Set MvPolynomial

set_option autoImplicit false

namespace Langlands.Analysis

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [TopologicalSpace X]

local notation "Joint" => ι ⊕ κ

/-- The active coordinates range in open intervals just below the thresholds.
The central coordinates are unrestricted. -/
def logarithmicSamplingRegion (ι : Type*) (r : κ → ℝ) : Set (ι ⊕ κ → ℝ) :=
  {x | ∀ i, x (Sum.inr i) ∈ Ioo (r i - 1) (r i)}

/-- A common exponential bound on the exponents gives a growth estimate of
the same polynomial degree for the sum, uniformly in compact parameter sets. -/
theorem HasNormalLogarithmicPolynomialBounds.exists_growth_bound
    {V : Set X} {r : κ → ℝ} {p : (Joint → ℂ) → X → MvPolynomial Joint ℂ}
    (h : HasNormalLogarithmicPolynomialBounds V r p) {K : Set X} (hK : K ⊆ V) (hc : IsCompact K)
    (d : ℕ) (hd : ∀ θ z, (p θ z).totalDegree ≤ d) (η : Module.Dual ℝ (Joint → ℝ))
    (hη : ∀ z ∈ K, ∀ θ, p θ z ≠ 0 → ∀ u : Joint → ℝ, (∀ i, u (Sum.inr i) ≤ 0) →
      (logarithmicExponentEvaluation θ u).re ≤ η u) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ K, ∀ x : Joint → ℝ, (∀ i, x (Sum.inr i) ≤ r i - 1) →
      ∀ a : ℂ, HasSum (fun θ => logarithmicPolynomialTerm (p θ z) θ x) a →
        ‖a‖ ≤ C * (1 + ‖x‖) ^ d * Real.exp (η x) := by
  classical
  let U := logarithmicSamplingRegion ι r
  have hU : IsOpen U := by
    have he : U = ⋂ i, (fun x : Joint → ℝ => x (Sum.inr i)) ⁻¹' Ioo (r i - 1) (r i) := by
      ext x
      simp only [U, logarithmicSamplingRegion, mem_ofPred, mem_iInter, mem_preimage]
    rw [he]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply _)
  have hne : U.Nonempty := by
    refine ⟨Sum.elim 0 (fun i => r i - 1 / 2), fun i => ?_⟩
    rw [Sum.elim_inr, mem_Ioo]
    constructor <;> linarith
  obtain ⟨m, pts, A, hA, hpol⟩ := exists_mvPolynomial_eval_bound d hU hne
  let y (j : Fin m) := (pts j).val
  choose b hb hbound using fun j => h K hK hc (y j) (fun i => ((pts j).property i).2)
  let w (θ : Joint → ℂ) := ∑ j, ‖b j θ‖ * Real.exp (-η (y j))
  have hw : Summable w := summable_sum fun j _ => (hb j).norm.mul_right _
  have hwpos (θ) : 0 ≤ w θ := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨max 1 (A * ∑' θ, w θ), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro z hz x hx a ha
  let c := A * (1 + ‖x‖) ^ d * Real.exp (η x)
  let T (θ : Joint → ℂ) := logarithmicPolynomialTerm (p θ z) θ x
  have hT (θ) : ‖T θ‖ ≤ c * w θ := by
    by_cases hθ : p θ z = 0
    · simp only [T, hθ, logarithmicPolynomialTerm, map_zero, zero_mul, norm_zero]
      exact mul_nonneg (by unfold c; positivity) (hwpos _)
    let P (v : Joint → ℝ) := eval (fun i => (v i : ℂ)) (p θ z)
    let E (v : Joint → ℝ) := Real.exp (logarithmicExponentEvaluation θ v).re
    have he (j : Fin m) : E x ≤ E (y j) * Real.exp (-η (y j)) * Real.exp (η x) := by
      have hxy : ∀ i, (x - y j) (Sum.inr i) ≤ 0 := fun i =>
        sub_nonpos.mpr ((hx i).trans ((pts j).property i).1.le)
      have hi := hη z hz θ hθ _ hxy
      rw [map_sub, Complex.sub_re, map_sub] at hi
      unfold E
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith
    have hs (j : Fin m) : ‖P (y j)‖ * E x ≤
        ‖b j θ‖ * Real.exp (-η (y j)) * Real.exp (η x) := by
      have hp : ‖P (y j)‖ * E (y j) ≤ ‖b j θ‖ := by
        simpa only [P, E, logarithmicPolynomialTerm, norm_mul, Complex.norm_exp] using
          (hbound j θ z hz).trans (Real.le_norm_self _)
      calc
        _ ≤ ‖P (y j)‖ * (E (y j) * Real.exp (-η (y j)) * Real.exp (η x)) :=
          mul_le_mul_of_nonneg_left (he j) (norm_nonneg _)
        _ = ‖P (y j)‖ * E (y j) * Real.exp (-η (y j)) * Real.exp (η x) := by ring
        _ ≤ _ := by gcongr
    simp only [T, logarithmicPolynomialTerm, norm_mul, Complex.norm_exp]
    calc
      _ ≤ (A * (1 + ‖x‖) ^ d * ∑ j, ‖P (y j)‖) * E x :=
        mul_le_mul_of_nonneg_right (hpol _ (hd θ z) x) (Real.exp_nonneg _)
      _ = A * (1 + ‖x‖) ^ d * ∑ j, ‖P (y j)‖ * E x := by rw [← Finset.sum_mul, mul_assoc]
      _ ≤ A * (1 + ‖x‖) ^ d * ∑ j, ‖b j θ‖ * Real.exp (-η (y j)) * Real.exp (η x) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hs j) (by positivity)
      _ = c * w θ := by rw [← Finset.sum_mul]; unfold c w; ring
  have habs : Summable fun θ => ‖T θ‖ :=
    (hw.mul_left c).of_nonneg_of_le (fun _ => norm_nonneg _) hT
  calc
    _ = ‖∑' θ, T θ‖ := congrArg norm ha.tsum_eq.symm
    _ ≤ ∑' θ, ‖T θ‖ := norm_tsum_le_tsum_norm habs
    _ ≤ ∑' θ, c * w θ := habs.tsum_le_tsum hT (hw.mul_left c)
    _ = c * ∑' θ, w θ := tsum_mul_left
    _ = (A * ∑' θ, w θ) * (1 + ‖x‖) ^ d * Real.exp (η x) := by unfold c; ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

open Filter Topology

/-- A bound for each face, locally uniform in the complementary coordinates,
gives one bound on the whole nonpositive orthant. The argument may carry
arbitrary additional data beyond its root coordinates. -/
theorem exists_uniform_bound_of_logarithmic_face_bounds {Y : Type*}
    (root : Y → ι → ℝ) (f w : Y → ℝ) (hw : ∀ a, 0 ≤ w a)
    (h : ∀ (S : Set ι) (y : (Sᶜ : Set ι) → ℝ), (∀ j, y j ≤ 0) →
      ∃ (C : ℝ) (r : S → ℝ) (W : Set ((Sᶜ : Set ι) → ℝ)), W ∈ 𝓝 y ∧
        ∀ a, (∀ i, root a i ≤ 0) → (∀ i : S, root a i.val ≤ r i) →
          (fun j : (Sᶜ : Set ι) => root a j.val) ∈ W → f a ≤ C * w a) :
    ∃ C : ℝ, 0 < C ∧ ∀ a, (∀ i, root a i ≤ 0) → f a ≤ C * w a := by
  classical
  let cube : Set (ι → ℝ) := Set.univ.pi (fun _ => Icc 0 1)
  have hc : IsCompact cube := isCompact_univ_pi fun _ => isCompact_Icc
  let coord (a : Y) (i : ι) := Real.exp (root a i)
  have hloc (x : ι → ℝ) (hx : x ∈ cube) :
      ∃ (C : ℝ) (U : Set (ι → ℝ)), U ∈ 𝓝 x ∧
        ∀ a, (∀ i, root a i ≤ 0) → coord a ∈ U → f a ≤ C * w a := by
    let S := {i | x i = 0}
    let L (v : ι → ℝ) (j : (Sᶜ : Set ι)) := Real.log (v j.val)
    have hL : ContinuousAt L x := by
      refine continuousAt_pi.mpr fun j => ?_
      exact (continuous_apply j.val).continuousAt.log (show x j.val ≠ 0 from j.property)
    have hnon (j : (Sᶜ : Set ι)) : L x j ≤ 0 :=
      Real.log_nonpos (hx j.val (mem_univ _)).1 (hx j.val (mem_univ _)).2
    obtain ⟨C, r, W, hW, hb⟩ := h S (L x) hnon
    refine ⟨C, {v | ∀ i : S, v i.val < Real.exp (r i)} ∩ L ⁻¹' W,
      inter_mem ?_ (hL hW), ?_⟩
    · refine Filter.eventually_all.mpr fun i => ?_
      exact (continuous_apply i.val).continuousAt.eventually
        (gt_mem_nhds (show x i.val < Real.exp (r i) from
          (show x i.val = 0 from i.property).symm ▸ Real.exp_pos _))
    · intro a ha hu
      refine hb a ha (fun i => (Real.exp_lt_exp.mp (hu.1 i)).le) ?_
      have hcoord : L (coord a) = fun j : (Sᶜ : Set ι) => root a j.val := by
        funext j
        exact Real.log_exp _
      rw [← hcoord]
      exact hu.2
  choose! C U hU hbound using hloc
  obtain ⟨t, ht, hcover⟩ := hc.elim_nhds_subcover U hU
  obtain ⟨D, hD⟩ := (t.finite_toSet.image C).bddAbove
  refine ⟨max 1 D, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun a ha => ?_⟩
  have hmem : coord a ∈ cube := fun i _ => ⟨Real.exp_nonneg _, Real.exp_le_one_iff.mpr (ha i)⟩
  obtain ⟨x, hx, hu⟩ := mem_iUnion₂.mp (hcover hmem)
  exact (hbound x (ht x hx) a ha hu).trans (mul_le_mul_of_nonneg_right
    ((hD (mem_image_of_mem C hx)).trans (le_max_right _ _)) (hw a))

end Langlands.Analysis
