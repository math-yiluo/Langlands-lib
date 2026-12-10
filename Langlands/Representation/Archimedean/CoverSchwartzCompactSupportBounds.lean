import Langlands.Representation.Archimedean.CoverSchwartzSeries

/-! # Bounds for compactly supported Schwartz tests -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Filter Langlands.RealReductive MeasureTheory Set
open scoped Topology

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] (p : E →* G)
  [MeasurableSpace E] (μ : Measure E)

local notation "Dir" => R.lieAlgebra ⊕ R.lieAlgebra
local notation "Γ" => coverLeftRightOneParameter R p
local notation "S" => CoverSchwartzSpace R p μ
local notation "O" => coverSchwartzOrbitDerivative R p μ
local notation "L" => coverSchwartzDerivativeCLM R p μ

/-- Evaluating a canonical mixed orbit word is complex-linear in the test. -/
def coverSchwartzOrbitDerivativeLinear (w : List Dir) (z : E × E) : S →ₗ[ℂ] ℂ where
  toFun f := O f w z
  map_add' f g := congrFun
    (coverSchwartzOrbitDerivative_eq R p μ (f + g)
      (fun v y => O f v y + O g v y) rfl
      (fun i v y => ((coverSchwartzOrbitDerivative_spec R p μ f).2.1 i v y).add
        ((coverSchwartzOrbitDerivative_spec R p μ g).2.1 i v y)) w) z
  map_smul' c f := congrFun
    (coverSchwartzOrbitDerivative_eq R p μ (c • f)
      (fun v y => c * O f v y) rfl
      (fun i v y => ((coverSchwartzOrbitDerivative_spec R p μ f).2.1 i v y).const_mul c) w) z

omit [IsTopologicalGroup E] in
@[simp] theorem coverSchwartzOrbitDerivativeLinear_apply (w : List Dir) (z : E × E) (f : S) :
    coverSchwartzOrbitDerivativeLinear R p μ w z f = O f w z := rfl

omit [IsTopologicalGroup E] in
private theorem coverSchwartzOrbitDerivative_diagonal (f : S) (w : List Dir) (g : E) (z : E × E) :
    O f w ((g, g) * z) = O f w z := by
  induction w generalizing z with
  | nil => simp [coverSchwartzOrbitDerivative, iteratedRightDerivative, coverLeftRightOrbit,
      mul_assoc]
  | cons i w ih =>
      have hd := (coverSchwartzOrbitDerivative_spec R p μ f).2.1 i w
      apply (hd ((g, g) * z)).unique
      convert hd z using 1
      funext t
      rw [mul_assoc, ih]

variable (hp : IsFiniteCentralCover p)

include hp in
private theorem coverSchwartzOrbitDerivative_eq_zero_off (f : S) (w : List Dir) (z : E × E)
    (hz : z.1⁻¹ * z.2 ∉ tsupport f.val) : O f w z = 0 := by
  induction w generalizing z with
  | nil =>
      change f.val (z.1⁻¹ * z.2) = 0
      exact image_eq_zero_of_notMem_tsupport hz
  | cons i w ih =>
      let a : ℝ → E × E := fun t => z * Γ i (Multiplicative.ofAdd t)
      have ha : Continuous a := continuous_const.mul (R.continuous_coverLeftRightOneParameter p hp i)
      have hzero : a 0 = z := by
        have h : Multiplicative.ofAdd (0 : ℝ) = 1 := rfl
        simp [a, h]
      have hc : Continuous (fun t => (a t).1⁻¹ * (a t).2) := ha.fst.inv.mul ha.snd
      have hn : ∀ᶠ t in 𝓝 (0 : ℝ), (a t).1⁻¹ * (a t).2 ∉ tsupport f.val :=
        hc.continuousAt (isClosed_closure.isOpen_compl.mem_nhds (by rwa [hzero]))
      exact ((coverSchwartzOrbitDerivative_spec R p μ f).2.1 i w z).unique
        ((hasDerivAt_const _ _).congr_of_eventuallyEq (hn.mono fun t ht => ih (a t) ht))

include hp in
/-- A compactly supported Schwartz function has globally bounded mixed
orbit words. They depend on the relative group element and vanish off
the support of the test in that variable. -/
theorem exists_norm_coverSchwartzOrbitDerivative_le (f : S) (hf : HasCompactSupport f.val)
    (w : List Dir) : ∃ M ≥ (0 : ℝ), ∀ z, ‖O f w z‖ ≤ M := by
  let c (g : E) := O f w (1, g)
  have hc : Continuous c :=
    ((coverSchwartzOrbitDerivative_spec R p μ f).1 w).comp (continuous_const.prodMk continuous_id)
  obtain ⟨M, hM⟩ := hf.bddAbove_image hc.norm.continuousOn
  refine ⟨max 0 M, le_max_left _ _, fun z => ?_⟩
  have hz : O f w z = c (z.1⁻¹ * z.2) := by
    calc
      _ = O f w ((z.1, z.1) * (1, z.1⁻¹ * z.2)) := by
        simp only [Prod.mk_mul_mk, mul_one, mul_inv_cancel_left, Prod.mk.eta]
      _ = _ := coverSchwartzOrbitDerivative_diagonal R p μ f w z.1 _
  rw [hz]
  by_cases h : z.1⁻¹ * z.2 ∈ tsupport f.val
  · exact (hM ⟨_, h, rfl⟩).trans (le_max_right _ _)
  · have hh : c (z.1⁻¹ * z.2) = 0 := by
      apply coverSchwartzOrbitDerivative_eq_zero_off R p μ hp f w
      simpa only [Prod.fst, Prod.snd, inv_one, one_mul] using h
    rw [hh, norm_zero]
    exact le_max_left _ _

include hp in
/-- For a fixed finite collection of compactly supported Schwartz tests,
the orbit word and weighted `L¹` coordinate of a linear combination
admit bounds proportional to a common bound for its coefficients. -/
theorem exists_coverSchwartzCompactCombination_bounds {ι : Type*} (t : Finset ι) (f : ι → S)
    (hf : ∀ j, HasCompactSupport (f j).val) (w : List Dir) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (c : ι → ℂ) {B : ℝ}, (∀ j ∈ t, ‖c j‖ ≤ B) →
      (∀ z, ‖O (∑ j ∈ t, c j • f j) w z‖ ≤ C * B) ∧
      ‖L w m (∑ j ∈ t, c j • f j)‖ ≤ C * B := by
  choose D hD hbound using fun j => exists_norm_coverSchwartzOrbitDerivative_le R p μ hp (f j) (hf j) w
  let M (j : ι) := D j + ‖L w m (f j)‖
  have hM (j : ι) : 0 ≤ M j := add_nonneg (hD j) (norm_nonneg _)
  refine ⟨∑ j ∈ t, M j, Finset.sum_nonneg fun j _ => hM j, fun c B hc => ⟨?_, ?_⟩⟩
  · intro z
    let d := coverSchwartzOrbitDerivativeLinear R p μ w z
    change ‖d (∑ j ∈ t, c j • f j)‖ ≤ _
    rw [map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [map_smul, norm_smul, mul_comm (‖c j‖)]
    exact mul_le_mul ((hbound j z).trans (le_add_of_nonneg_right (norm_nonneg _)))
      (hc j hj) (norm_nonneg _) (hM j)
  · rw [map_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    rw [map_smul, norm_smul, mul_comm (‖c j‖)]
    exact mul_le_mul (le_add_of_nonneg_left (hD j)) (hc j hj) (norm_nonneg _) (hM j)

end Langlands.Archimedean
