import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Weighted bounds for compact families in a finite-dimensional function space -/

noncomputable section

open Set
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Analysis

/-- A pointwise continuous compact family of finite-dimensional span has a common bound
by a weight as soon as each member has such a bound. -/
theorem exists_uniform_weighted_bound_of_finiteDimensional_span
    {K X : Type*} [TopologicalSpace K] [CompactSpace K] (f : K → X → ℂ) (w : X → ℝ)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ (range f)))
    (hcont : ∀ x, Continuous (fun k => f k x)) (hw : ∀ x, 0 ≤ w x)
    (hbound : ∀ k, ∃ B : ℝ, ∀ x, ‖f k x‖ ≤ B * w x) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k x, ‖f k x‖ ≤ B * w x := by
  classical
  let V := Submodule.span ℂ (range f)
  have hmem (k : K) : f k ∈ V := Submodule.subset_span ⟨k, rfl⟩
  let v (k : K) : V := ⟨f k, hmem k⟩
  have hspan : ⊤ ≤ Submodule.span ℂ (range v) :=
    ((Submodule.span_range_subtype_eq_top_iff V hmem).2 rfl).ge
  let I := (linearIndepOn_empty ℂ (id : V → V)).extend (empty_subset (range v))
  let b : Module.Basis I ℂ V := Module.Basis.ofSpan hspan
  let : FiniteDimensional ℂ V := hfin
  let : Fintype I := FiniteDimensional.fintypeBasisIndex b
  have hv : Continuous v := (continuous_pi hcont).subtype_mk hmem
  have hbasis (i : I) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖(b i : X → ℂ) x‖ ≤ B * w x := by
    obtain ⟨k, hk⟩ := Module.Basis.ofSpan_subset hspan (mem_range_self i)
    obtain ⟨B, hB⟩ := hbound k
    refine ⟨max 0 B, le_max_left _ _, fun x => ?_⟩
    rw [← hk]
    exact (hB x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hw x))
  have hcoeff (i : I) : ∃ D : ℝ, 0 ≤ D ∧ ∀ k, ‖b.repr (v k) i‖ ≤ D := by
    have hc : Continuous (fun k => b.repr (v k) i) :=
      (b.coord i).continuous_of_finiteDimensional.comp hv
    obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨max 0 D, le_max_left _ _, fun k => (hD k (mem_univ _)).trans (le_max_right _ _)⟩
  choose B hB hBx using hbasis
  choose D hD hDk using hcoeff
  refine ⟨∑ i, D i * B i, Finset.sum_nonneg (fun i _ => mul_nonneg (hD i) (hB i)), ?_⟩
  intro k x
  have hsum := congrArg (fun u : V => (u : X → ℂ) x) (b.sum_repr (v k))
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, v] at hsum
  calc
    ‖f k x‖ = ‖∑ i, b.repr (v k) i * (b i : X → ℂ) x‖ := congrArg norm hsum.symm
    _ ≤ ∑ i, ‖b.repr (v k) i * (b i : X → ℂ) x‖ := norm_sum_le _ _
    _ ≤ ∑ i, (D i * B i) * w x := Finset.sum_le_sum fun i _ => by
      rw [norm_mul, mul_assoc]
      exact mul_le_mul (hDk i k) (hBx i x) (norm_nonneg _) (hD i)
    _ = (∑ i, D i * B i) * w x := (Finset.sum_mul _ _ _).symm

/-- The uniform bound for a compact family whose members share a pointwise weight. -/
def CompactFamilyWeightedBoundStatement : Prop :=
  ∀ {K X : Type} [TopologicalSpace K] [CompactSpace K] (f : K → X → ℂ) (w : X → ℝ),
    FiniteDimensional ℂ (Submodule.span ℂ (range f)) →
    (∀ x, Continuous (fun k => f k x)) → (∀ x, 0 ≤ w x) →
    (∀ k, ∃ B : ℝ, ∀ x, ‖f k x‖ ≤ B * w x) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k x, ‖f k x‖ ≤ B * w x

theorem compactFamilyWeightedBound : CompactFamilyWeightedBoundStatement :=
  fun f w hfin hc hw hb => exists_uniform_weighted_bound_of_finiteDimensional_span f w hfin hc hw hb

end Langlands.Analysis
