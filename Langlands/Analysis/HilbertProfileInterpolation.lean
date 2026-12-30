import Langlands.Analysis.ConeSquareIntegrableExponents
import Langlands.Analysis.PolynomialExponentialSpace
import Mathlib.LinearAlgebra.Dual.Basis

/-! # Hilbert-valued profiles from an open set of square-integrable slices -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Module
open scoped InnerProductSpace

namespace Langlands.Analysis

variable {V H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- A Hilbert-valued family synthesized from a basis of a finite-dimensional
space of scalar functions and a fixed family of coefficient vectors. -/
def HasHilbertProfiles (W : Submodule ℂ (V → ℂ)) (u : V → H) : Prop :=
  ∃ (b : Basis (Fin (finrank ℂ W)) ℂ W) (z : Fin (finrank ℂ W) → H),
    ∀ x, u x = ∑ j, (b j).val x • z j

namespace HasHilbertProfiles
variable {W : Submodule ℂ (V → ℂ)} {u : V → H}

theorem continuous [TopologicalSpace V] (h : HasHilbertProfiles W u)
    (hc : ∀ p ∈ W, Continuous p) : Continuous u := by
  obtain ⟨b, z, he⟩ := h
  rw [funext he]
  exact continuous_finsetSum _ fun j _ => (hc _ (b j).property).smul continuous_const

theorem inner_mem (h : HasHilbertProfiles W u) (v : H) :
    (fun x => ⟪v, u x⟫_ℂ) ∈ W := by
  obtain ⟨b, z, he⟩ := h
  have heq : (fun x => ⟪v, u x⟫_ℂ) = ∑ j, ⟪v, z j⟫_ℂ • (b j).val := by
    funext x
    simp only [he, inner_sum, inner_smul_right, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [heq]
  exact W.sum_mem fun j _ => W.smul_mem _ (b j).property

theorem rank_bound (h : HasHilbertProfiles W u) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range u)) ∧
      finrank ℂ (Submodule.span ℂ (Set.range u)) ≤ finrank ℂ W := by
  obtain ⟨b, z, he⟩ := h
  have hle : Submodule.span ℂ (Set.range u) ≤ Submodule.span ℂ (Set.range z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    rw [he]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self j))
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_range z)
  refine ⟨Submodule.finiteDimensional_of_le hle, (Submodule.finrank_mono hle).trans ?_⟩
  exact (finrank_range_le_card (R := ℂ) z).trans_eq (Fintype.card_fin _)

/-- A scalar estimate from a set of initial samples transfers with the
same constant to Hilbert norm. -/
theorem norm_le (h : HasHilbertProfiles W u) {x : V} {S : Set V} {C M : ℝ}
    (hscalar : ∀ p ∈ W, ∀ B : ℝ, (∀ y ∈ S, ‖p y‖ ≤ B) → ‖p x‖ ≤ C * B)
    (hM : ∀ y ∈ S, ‖u y‖ ≤ M) : ‖u x‖ ≤ C * M := by
  by_cases hx : u x = 0
  · rw [hx, norm_zero]
    simpa only [norm_zero] using hscalar (fun _ => 0) W.zero_mem M
      (fun y hy => by simpa only [norm_zero] using (norm_nonneg _).trans (hM y hy))
  have hb := hscalar _ (h.inner_mem (u x)) (‖u x‖ * M) fun y hy =>
    (norm_inner_le_norm (u x) (u y)).trans (mul_le_mul_of_nonneg_left (hM y hy) (norm_nonneg _))
  rw [← inner_self_re_eq_norm, inner_self_eq_norm_mul_norm, mul_left_comm C] at hb
  exact le_of_mul_le_mul_left hb (norm_pos_iff.mpr hx)

end HasHilbertProfiles

section Slices

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}

theorem exists_hilbertProfiles_of_separating (W : Submodule ℂ (V → ℂ)) [FiniteDimensional ℂ W]
    {f : V → Y → ℂ} (hf : ∀ y, (fun x => f x y) ∈ W)
    (hsep : ∀ p ∈ W, (∀ x, MemLp (f x) 2 ν → p x = 0) → p = 0) :
    ∃ u : V → Lp ℂ 2 ν, HasHilbertProfiles W u ∧ ∀ x, ⇑(u x) =ᵐ[ν] f x := by
  classical
  let b := Module.finBasis ℂ W
  let p (y : Y) : W := ⟨fun x => f x y, hf y⟩
  let S := {x | MemLp (f x) 2 ν}
  let a (j : Fin (finrank ℂ W)) (y : Y) := b.repr (p y) j
  have ha (j) : MemLp (a j) 2 ν := by
    obtain ⟨c, hc⟩ := exists_finsupp_eval_of_separating W S hsep (b.dualBasis j)
    have he : a j = fun y => ∑ x ∈ c.support, c x * f x.val y := by
      funext y
      rw [show a j y = b.dualBasis j (p y) from (b.dualBasis_apply _ _).symm]
      exact hc (p y)
    rw [he]
    exact memLp_finsetSum _ fun x _ => (show MemLp (f x.val) 2 ν from x.property).const_mul _
  let z (j) := (ha j).toLp (a j)
  refine ⟨fun x => ∑ j, (b j).val x • z j, ⟨b, z, fun _ => rfl⟩, fun x => ?_⟩
  have he : ⇑(∑ j, (b j).val x • z j) =ᵐ[ν] ∑ j, (b j).val x • a j := by
    refine (Lp.coeFn_finsetSum _ _).trans (eventuallyEq_sum fun j _ => ?_)
    exact (Lp.coeFn_smul _ _).trans ((ha j).coeFn_toLp.const_smul _)
  refine he.trans (Eventually.of_forall fun y => ?_)
  have hsum := congrArg (fun q : W => q.val x) (b.sum_repr (p y))
  simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    at hsum ⊢
  exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans hsum

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] {μ : Measure V} [μ.IsOpenPosMeasure]
  {ι : Type*} [Fintype ι] {r : ι → V →ₗ[ℝ] ℂ} {d : ℕ}

omit [MeasurableSpace V] in
theorem continuous_of_mem_polyExpSpace {g : V → ℂ} (hg : g ∈ polyExpSpace r d) :
    Continuous g := by
  obtain ⟨p, rfl⟩ := hg
  exact continuous_finsetSum _ fun i _ =>
    (continuous_of_mem_polynomialFunctions (p i).property).mul
      (Complex.continuous_exp.comp (r i).continuous_of_finiteDimensional)

/-- Product square integrability on a nonempty open region suffices to
recover every slice, even at heights outside the region. -/
theorem exists_hilbertProfiles_of_memLp [SFinite μ] [SFinite ν]
    {f : V → Y → ℂ} (hf : ∀ y, (fun x => f x y) ∈ polyExpSpace r d)
    {U : Set V} (hU : IsOpen U) (hne : U.Nonempty)
    (hi : MemLp (fun p : V × Y => f p.1 p.2) 2 ((μ.restrict U).prod ν)) :
    ∃ u : V → Lp ℂ 2 ν, HasHilbertProfiles (polyExpSpace r d) u ∧
      Continuous u ∧ ∀ x, ⇑(u x) =ᵐ[ν] f x := by
  have ha : ∀ᵐ x ∂μ.restrict U, MemLp (f x) 2 ν := by
    have hsq := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi
    filter_upwards [hi.aestronglyMeasurable.prodMk_left, hsq.prod_right_ae] with x hx hx'
    exact (memLp_two_iff_integrable_sq_norm hx).mpr hx'
  let _ := finiteDimensional_polyExpSpace r d
  have hsep (p) (hp : p ∈ polyExpSpace r d)
      (hz : ∀ x, MemLp (f x) 2 ν → p x = 0) : p = 0 := by
    have he : p =ᵐ[μ.restrict U] (fun _ => 0) := ha.mono hz
    have ho := Measure.eqOn_open_of_ae_eq he hU
      (continuous_of_mem_polyExpSpace hp).continuousOn continuousOn_const
    have hmem := PolyExpLimit.mem_loose_of_isPolyExpWithin (isPolyExpWithin_of_mem_polyExpSpace hp)
    exact funext (PolyExpLimit.eq_zero_of_eqOn_open hmem hU hne fun _ hx => ho hx)
  obtain ⟨u, hu, he⟩ := exists_hilbertProfiles_of_separating _ hf hsep
  exact ⟨u, hu, hu.continuous (fun _ h => continuous_of_mem_polyExpSpace h), he⟩

end Slices
end Langlands.Analysis
