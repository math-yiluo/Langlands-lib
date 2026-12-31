import Langlands.Stabilization.Local.Archimedean.DefectDerivativeBound
import Langlands.Stabilization.Local.Archimedean.DiscriminantBoundProof
import Langlands.Stabilization.Local.Archimedean.SingularDerivativeBoundProof
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-! # Bounded derivatives on the real strongly regular set

In Mœglin–Waldspurger IX.8.2 the central action turns bounds on finitely many generators
into estimates with one exponent for all operators. A smooth cutoff lets us apply IX.8.1
on the complement of the real hyperplanes. Continuity then gives the estimate on the
entire smaller regular chart.
-/

noncomputable section

set_option autoImplicit false

open Metric Set Filter
open scoped ContDiff Topology

namespace Langlands.Stabilization.Local.Archimedean

open SingularDerivativeBoundProof

universe z t

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "P" => MvPolynomial (Fin n) ℂ

private lemma op_one (φ : E → ℂ) (x : E) : evalOp φ x 1 = φ x := by
  have h : euclideanMonomialOperator 0 φ = φ := by
    simp [euclideanMonomialOperator, List.foldr_fixed]
  simp [evalOp_apply, constantCoefficientOperator, h]

private lemma diff_X {s : Set E} (hs : IsOpen s) {φ : E → ℂ} (h : ContDiffOn ℝ ∞ φ s)
    {x : E} (hx : x ∈ s) (U : P) (i : Fin n) :
    fderiv ℝ (constantCoefficientOperator U φ) x (EuclideanSpace.single i 1) =
      evalOp φ x (U * MvPolynomial.X i) := by
  rw [fderiv_constantCoefficientOperator hs h hx, dirPoly_apply]
  simp [EuclideanSpace.single, PiLp.single_apply, ite_smul]

/-- Local composition of constant-coefficient operators. On an open set where `φ` and `ψ`
are smooth and `ψ = V(∂)φ`, applying `U(∂)` to `ψ` gives `(UV)(∂)φ`. -/
lemma derivative_product_on {s : Set E} (hs : IsOpen s) {φ ψ : E → ℂ}
    (h : ContDiffOn ℝ ∞ φ s) (k : ContDiffOn ℝ ∞ ψ s) (V : P)
    (hv : EqOn ψ (constantCoefficientOperator V φ) s) (U : P) :
    EqOn (constantCoefficientOperator (U * V) φ) (constantCoefficientOperator U ψ) s := by
  induction U using MvPolynomial.induction_on with
  | C c =>
    intro x hx
    rw [← evalOp_apply, ← evalOp_apply, ← MvPolynomial.smul_eq_C_mul, map_smul,
      ← mul_one (MvPolynomial.C c), ← MvPolynomial.smul_eq_C_mul, map_smul,
      op_one, hv hx, evalOp_apply]
  | add U W hU hW =>
    intro x hx
    rw [add_mul, ← evalOp_apply, ← evalOp_apply, map_add, map_add]
    simp only [evalOp_apply, hU hx, hW hx]
  | mul_X U i ih =>
    intro x hx
    rw [mul_right_comm, ← evalOp_apply, ← evalOp_apply, ← diff_X hs h hx, ← diff_X hs k hx,
      (ih.eventuallyEq_of_mem (hs.mem_nhds hx)).fderiv_eq]

private lemma dense_cut {k : ℕ} (l : Fin k → Module.Dual ℝ E) (hl : ∀ i, l i ≠ 0) :
    Dense {x | ∀ i, l i x ≠ 0} := by
  have : NeBot (𝓝[{x : ℝ | IsUnit x}] 0) := by
    simp only [isUnit_iff_ne_zero]
    exact inferInstanceAs (NeBot (𝓝[≠] (0 : ℝ)))
  rw [ofPred_forall]
  apply dense_iInter_of_isOpen
  · exact fun i => isOpen_ne_fun (l i).continuous_of_finiteDimensional continuous_const
  · intro i
    change Dense (↑(l i).ker : Set E)ᶜ
    rw [← interior_eq_empty_iff_dense_compl, ← not_nonempty_iff_eq_empty]
    exact fun h => hl i (LinearMap.ker_eq_top.mp ((l i).ker.eq_top_of_nonempty_interior' h))

/-- Localize to the chart while preserving every derivative on the closed unit ball. -/
private lemma cut_off {s : Set E} (hs : IsOpen s) {φ : E → ℂ}
    (h : ContDiffOn ℝ ∞ φ (ball 0 2 ∩ s)) : ∃ ψ : E → ℂ, ContDiffOn ℝ ∞ ψ s ∧
    ∀ D, EqOn (constantCoefficientOperator D ψ) (constantCoefficientOperator D φ)
      (closedBall 0 1 ∩ s) := by
  let b : ContDiffBump (0 : E) := ⟨4 / 3, 5 / 3, by norm_num, by norm_num⟩
  let ψ : E → ℂ := fun x => b x • φ x
  have hψ : ContDiffOn ℝ ∞ ψ s := by
    intro x hx
    by_cases h2 : x ∈ ball (0 : E) 2
    · exact (b.contDiffAt.smul (h.contDiffAt
        ((isOpen_ball.inter hs).mem_nhds ⟨h2, hx⟩))).contDiffWithinAt
    · have hout : x ∉ tsupport b := by
        rw [b.tsupport_eq]
        exact fun hx => h2 (closedBall_subset_ball (by norm_num [b] : b.rOut < 2) hx)
      apply ContDiffAt.contDiffWithinAt
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hout] with y hy
      simp [ψ, hy]
  refine ⟨ψ, hψ, fun D x hx => ?_⟩
  have hsub : ball 0 b.rIn ∩ s ⊆ ball (0 : E) 2 ∩ s :=
    inter_subset_inter_left _ (ball_subset_ball (by norm_num [b]))
  have heq : EqOn ψ (constantCoefficientOperator 1 φ) (ball 0 b.rIn ∩ s) := by
    intro y hy
    rw [← evalOp_apply, op_one]
    simp [ψ, b.one_of_mem_closedBall (ball_subset_closedBall hy.1)]
  have hmem : x ∈ ball 0 b.rIn ∩ s :=
    ⟨closedBall_subset_ball (by norm_num [b] : 1 < b.rIn) hx.1, hx.2⟩
  simpa using (derivative_product_on (isOpen_ball.inter hs) (h.mono hsub)
    (hψ.mono inter_subset_right) 1 heq D hmem).symm

/-- Take the supremum of the generator exponents in (5). Use (6) on the larger open
chart so that composition is valid even at the boundary of the closed unit ball. -/
private lemma chart_exponent {Z : Type z} {F : Type t} (reg : Set E) (hr : IsOpen reg)
    (R : Finset (E →ₗ[ℝ] ℂ)) (hc : Z → P) {m : ℕ} (U : Fin m → P)
    (gen : ∀ D, ∃ zs : Fin m → Z, D = ∑ i, U i * hc (zs i))
    (act : Z → F → F) (φ : F → E → ℂ)
    (hφ : ∀ f, ContDiffOn ℝ ∞ (φ f) (ball 0 2 ∩ reg))
    (central : ∀ z f, EqOn (φ (act z f)) (constantCoefficientOperator (hc z) (φ f))
      (ball 0 2 ∩ reg))
    (bounds : ∀ D : P, ∃ N : ℕ, ∀ f, IsBoundedWithExponent (closedBall 0 1) reg R N
      (constantCoefficientOperator D (φ f))) :
    ∃ N : ℕ, ∀ D f, IsBoundedWithExponent (closedBall 0 1) reg R N
      (constantCoefficientOperator D (φ f)) := by
  choose N hN using fun i => bounds (U i)
  refine ⟨Finset.univ.sup N, fun D f => ?_⟩
  obtain ⟨zs, rfl⟩ := gen D
  have h i := (hN i (act (zs i) f)).mono isBounded_closedBall (Finset.Subset.refl R)
    (Finset.le_sup (f := N) (Finset.mem_univ i))
  unfold IsBoundedWithExponent at h
  choose c hC using h
  refine ⟨∑ i, c i, fun x hx => ?_⟩
  have h2 : x ∈ ball 0 2 ∩ reg := ⟨closedBall_subset_ball (by norm_num : (1 : ℝ) < 2) hx.1, hx.2⟩
  rw [← evalOp_apply, map_sum]
  apply le_trans (mul_le_mul_of_nonneg_right (norm_sum_le _ _)
    (pow_nonneg (rootDiscriminant_nonneg _ _) _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [evalOp_apply, derivative_product_on (isOpen_ball.inter hr) (hφ f) (hφ _)
    _ (central (zs i) f) (U i) h2]
  exact hC i x hx

/-- MW IX.8.2, the bound on the strongly regular set just before (7). -/
theorem defectDerivativeBound : DefectDerivativeBoundStatement.{z, t} := by
  intro n Z F reg hr R cut hc m U gen act φ hφ central bounds D f
  obtain ⟨N, hN⟩ := chart_exponent reg hr R hc U gen act φ hφ central bounds
  let s := {x | ∀ i, cut.l i x ≠ 0}
  have h12 : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ ball 0 2 :=
    closedBall_subset_ball (by norm_num)
  have hsub : ball 0 2 ∩ s ⊆ ball 0 2 ∩ reg := fun x hx => ⟨hx.1, cut.regular x hx.1 hx.2⟩
  obtain ⟨ψ, hψ, heq⟩ := cut_off (isOpen_regular cut.l) ((hφ f).mono hsub)
  obtain ⟨Ds, hDs⟩ := singularDerivativeBound n cut.k cut.l cut.nonzero N D
  choose c hC using fun V => hN V f
  have hbound : ∀ V x, x ∈ closedBall 0 1 → x ∈ s →
      ‖constantCoefficientOperator V ψ x‖ ≤ max (c V) 0 * ((∏ i, |cut.l i x|) ^ N)⁻¹ := by
    intro V x hx hs
    have hpos : 0 < ∏ i, |cut.l i x| := Finset.prod_pos fun i _ => abs_pos.mpr (hs i)
    rw [heq V (show x ∈ closedBall 0 1 ∩ s from ⟨hx, hs⟩), ← div_eq_mul_inv,
      le_div_iff₀ (pow_pos hpos _)]
    have hpow := pow_le_pow_left₀ hpos.le (cut.compare x hx) N
    apply (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)).trans
    exact (hC V x ⟨hx, cut.regular x (h12 hx) hs⟩).trans (le_max_left _ _)
  have hB := hDs (fun V => max (c V) 0) (fun V => le_max_right _ _) ψ hψ hbound
  refine ⟨(Ds.map (fun V => max (c V) 0)).sum, fun x hx => ?_⟩
  have hcl : x ∈ closure (ball 0 1 ∩ s) :=
    (dense_cut cut.l cut.nonzero).open_subset_closure_inter isOpen_ball hx.1
  have hcont := (contDiffOn_constantCoefficientOperator (isOpen_ball.inter hr) (hφ f) D).contDiffAt
    ((isOpen_ball.inter hr).mem_nhds ⟨h12 (ball_subset_closedBall hx.1), hx.2⟩)
  apply ContinuousWithinAt.closure_le hcl hcont.continuousAt.norm.continuousWithinAt
    continuousWithinAt_const
  intro y hy
  have hy' := ball_subset_closedBall hy.1
  rw [← heq D ⟨hy', hy.2⟩]
  exact hB y hy' hy.2

end Langlands.Stabilization.Local.Archimedean
