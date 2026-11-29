import Langlands.Global.IntertwiningDifference.Roots
import Langlands.Global.IntertwiningDifference.Separation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Assembling translation polynomials from families of roots -/

noncomputable section

open Polynomial

set_option autoImplicit false

namespace Langlands.Global

variable {Γ : Type*} [Group Γ]

/-- A multiset of functions can be enumerated by `Fin k`, by members of the multiset and with the
same product of linear factors at every parameter. -/
theorem exists_fin_enum_of_multiset {E : Type*} (Z : Multiset (E → ℂ)) :
    ∃ (k : ℕ) (root : Fin k → E → ℂ), (∀ j, root j ∈ Z) ∧
      ∀ lam, ∏ j, (X - C (root j lam)) = (Z.map fun ρ => X - C (ρ lam)).prod := by
  refine ⟨Z.toList.length, fun j => Z.toList.get j, fun j => ?_, fun lam => ?_⟩
  · exact Multiset.mem_toList.mp (List.get_mem _ _)
  · have hL : (Z.toList.map fun ρ => X - C (ρ lam)) =
        List.ofFn (fun j => X - C (Z.toList.get j lam)) := by
      conv_lhs => rw [← List.ofFn_get Z.toList]
      rw [List.map_ofFn]
      rfl
    conv_rhs => rw [← Multiset.coe_toList Z]
    rw [Multiset.map_coe, Multiset.prod_coe, hL, List.prod_ofFn]

/-- For multisets `Z' ≤ Z` of polynomials, the product of `Z` in left translation by `t`
annihilates whatever the product of `Z'` does. -/
theorem aeval_multiset_prod_eq_zero_of_le (t : Γ) {Z Z' : Multiset ℂ[X]} (hle : Z' ≤ Z)
    {Ψ : Γ → ℂ} (h : aeval (leftTranslationEnd t) Z'.prod Ψ = 0) :
    aeval (leftTranslationEnd t) Z.prod Ψ = 0 := by
  obtain ⟨W, rfl⟩ := Multiset.le_iff_exists_add.mp hle
  rw [Multiset.prod_add, mul_comm, map_mul, Module.End.mul_apply, h, map_zero]

/-- A function `λ ↦ a exp(L λ)` with `L` complex linear is entire in every linear
coordinate system. -/
theorem differentiable_const_mul_exp_comp {E : Type*} [AddCommGroup E] [Module ℂ E]
    (a : ℂ) (L : E →ₗ[ℂ] ℂ) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] E) :
    Differentiable ℂ ((fun lam => a * Complex.exp (L lam)) ∘ e) := by
  let L' : (Fin n → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (L ∘ₗ e.toLinearMap)
  have h : ((fun lam => a * Complex.exp (L lam)) ∘ e) = fun s => a * Complex.exp (L' s) := rfl
  rw [h]
  exact (L'.differentiable.cexp).const_mul a

/-- Enumeration of a multiset of labels by `Fin k`, compatible with products of linear factors
attached to the labels. -/
theorem exists_fin_enum_of_multiset' {α E : Type*} (Z : Multiset α) (g : α → E → ℂ) :
    ∃ (k : ℕ) (z : Fin k → α), (∀ j, z j ∈ Z) ∧
      ∀ lam, ∏ j, (X - C (g (z j) lam)) = (Z.map fun a => X - C (g a lam)).prod := by
  refine ⟨Z.toList.length, fun j => Z.toList.get j, fun j => ?_, fun lam => ?_⟩
  · exact Multiset.mem_toList.mp (List.get_mem _ _)
  · have hL : (Z.toList.map fun a => X - C (g a lam)) =
        List.ofFn (fun j => X - C (g (Z.toList.get j) lam)) := by
      conv_lhs => rw [← List.ofFn_get Z.toList]
      rw [List.map_ofFn]
      rfl
    conv_rhs => rw [← Multiset.coe_toList Z]
    rw [Multiset.map_coe, Multiset.prod_coe, hL, List.prod_ofFn]

/-- The algebraic assembly of Bernstein–Lapid §8.5. For finite index types, functions `Φ j λ`
are sums `∑ i, Ψ i j λ` for `λ ∈ S`, whose summands are annihilated, for `λ ∈ S`, by
`∏_{r ∈ roots D i j} (T_t - κᵢⱼ e^{Aᵢ λ} r)`, with `κᵢⱼ ≠ 0`, polynomials `D i j` without the root
`0`, and complex linear forms `Aᵢ` that take real nonzero values at one point `λ₀`. Let `f ≠ 0`.
Then there are finitely many root functions `root`, differentiable in every linear coordinate
system, such that `∏ (T_t - root m λ)` annihilates every `Φ j λ` for `λ ∈ S`, and at some
parameter no `root m` is a root of `f`. -/
theorem exists_roots_of_terms {E : Type*} [AddCommGroup E] [Module ℂ E] (t : Γ)
    {ι I : Type*} [Fintype ι] [Fintype I] (f : ℂ[X]) (hf : f ≠ 0)
    (κ : I → ι → ℂ) (hκ : ∀ i j, κ i j ≠ 0) (A : I → E →ₗ[ℂ] ℂ) (D : I → ι → ℂ[X])
    (hD : ∀ i j, (D i j).eval 0 ≠ 0) (S : Set E) (Φ : ι → E → Γ → ℂ)
    (Ψ : I → ι → E → Γ → ℂ) (hΦ : ∀ lam ∈ S, ∀ j, Φ j lam = ∑ i, Ψ i j lam)
    (hΨ : ∀ lam ∈ S, ∀ i j, aeval (leftTranslationEnd t)
      ((D i j).roots.map fun r => X - C (κ i j * Complex.exp (A i lam) * r)).prod
        (Ψ i j lam) = 0)
    (lam₀ : E) (c : I → ℝ) (hc : ∀ i, A i lam₀ = c i) (hc0 : ∀ i, c i ≠ 0) :
    ∃ (k : ℕ) (root : Fin k → E → ℂ),
      (∀ (j : Fin k) (n : ℕ) (e : (Fin n → ℂ) ≃ₗ[ℂ] E), Differentiable ℂ (root j ∘ e)) ∧
      (∃ lam₁ : E, ∀ j, f.eval (root j lam₁) ≠ 0) ∧
      ∀ lam ∈ S, ∀ j, aeval (leftTranslationEnd t) (∏ m, (X - C (root m lam))) (Φ j lam) = 0 := by
  classical
  let g : (I × ι) × ℂ → E → ℂ := fun a lam => κ a.1.1 a.1.2 * Complex.exp (A a.1.1 lam) * a.2
  let Zij : I → ι → Multiset ((I × ι) × ℂ) := fun i j => (D i j).roots.map fun r => ((i, j), r)
  let Z : Multiset ((I × ι) × ℂ) := ∑ i, ∑ j, Zij i j
  obtain ⟨k, z, hz, hprod⟩ := exists_fin_enum_of_multiset' Z g
  have hmemZ : ∀ a ∈ Z, a.2 ≠ 0 := by
    intro a ha
    simp only [Z, Multiset.mem_sum, Finset.mem_univ, true_and] at ha
    obtain ⟨i, j, hij⟩ := ha
    simp only [Zij, Multiset.mem_map] at hij
    obtain ⟨r, hr, rfl⟩ := hij
    intro h0
    have h0' : r = 0 := h0
    rw [h0'] at hr
    exact hD i j ((Polynomial.mem_roots'.mp hr).2)
  refine ⟨k, fun j => g (z j), fun j n e => ?_, ?_, fun lam hlam j => ?_⟩
  · have h := differentiable_const_mul_exp_comp (κ (z j).1.1 (z j).1.2) (A (z j).1.1) n e
    exact h.mul_const _
  · obtain ⟨s, hs⟩ := exists_real_smul_eval_exp_ne_zero f hf
      (fun j : Fin k => κ (z j).1.1 (z j).1.2 * (z j).2)
      (fun j => mul_ne_zero (hκ _ _) (hmemZ _ (hz j))) (fun j => A (z j).1.1) lam₀
      (fun j => c (z j).1.1) (fun j => hc _) (fun j => hc0 _)
    refine ⟨(s : ℂ) • lam₀, fun j => ?_⟩
    have := hs j
    simpa only [g, mul_right_comm] using this
  · rw [hprod, hΦ lam hlam, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hle : Zij i j ≤ Z := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun i => ∑ j, Zij i j)
        (fun _ _ => Multiset.zero_le _) (Finset.mem_univ i))
      exact Finset.single_le_sum (f := fun j => Zij i j) (fun _ _ => Multiset.zero_le _)
        (Finset.mem_univ j)
    have h := hΨ lam hlam i j
    refine aeval_multiset_prod_eq_zero_of_le t (Multiset.map_le_map hle) ?_
    simpa only [Zij, Multiset.map_map, Function.comp_def, g] using h

end Langlands.Global
