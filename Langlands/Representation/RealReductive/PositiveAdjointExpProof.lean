import Langlands.Representation.RealReductive.PositiveAdjointExpStatement
import Langlands.Representation.RealReductive.AdjointEndExp

open Module Langlands.LinearAlgebra.WeightedBasis Langlands.RealReductive.AdjointEnd
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

namespace PositiveAdjoint

variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] {ι : Type v} [Fintype ι]
  (b : Basis ι ℂ L) (w : ι → ℝ)

private theorem pow_zero_of_strict (D : Module.End ℂ L)
    (hd : ∀ i, D (b i) ∈ Fgt b w (w i)) : D ^ Fintype.card ι = 0 := by
  classical
  let s (i : ι) := Finset.univ.filter fun j => w j < w i
  have hlt (i j : ι) (h : w i < w j) : (s i).card < (s j).card := by
    apply Finset.card_lt_card
    constructor
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans (Finset.mem_filter.mp hk).2 h⟩
    · intro he
      have hm : i ∈ s i := he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact lt_irrefl _ (Finset.mem_filter.mp hm).2
  have hpow (x : L) (n : ℕ) (i : ι) (hi : (s i).card < n) : b.repr ((D ^ n) x) i = 0 := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ← b.sum_repr ((D ^ n) x), map_sum, map_sum,
        Finsupp.finsetSum_apply]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : w j < w i
      · rw [ih j (lt_of_lt_of_le (hlt j i hj) (Nat.le_of_lt_succ hi)), zero_smul,
          map_zero, map_zero]; rfl
      · rw [map_smul, map_smul, Finsupp.smul_apply, hd j i hj, smul_zero]
  apply LinearMap.ext
  intro x
  apply b.repr.injective
  ext i
  rw [LinearMap.zero_apply, map_zero]
  apply hpow
  rw [← Finset.card_univ]
  exact Finset.card_lt_card ⟨Finset.subset_univ _, fun he =>
    lt_irrefl (w i) (Finset.mem_filter.mp (he (Finset.mem_univ i))).2⟩

private theorem upper_gr (T : Module.End ℂ L) (ht : ∀ i, T (b i) - b i ∈ Fgt b w (w i)) :
    IsUpper b w T ∧ gr b w T = 1 := by
  constructor
  · intro j
    have hj : T (b j) - b j ∈ Fge b w (w j) := supp_mono b (fun _ hi => le_of_lt hi) (ht j)
    simpa using add_mem hj (basis_mem_supp b (p := fun i => w j ≤ w i) (le_refl (w j)))
  · apply b.ext
    intro j
    have hj := projEq_eq_zero b w (ht j)
    rw [map_sub, projEq_eq_self b w (basis_mem_supp b rfl : b j ∈ Wt b w (w j))] at hj
    rw [gr_basis, sub_eq_zero.mp hj, Module.End.one_apply]

private theorem select_det (T : Module.End ℂ L) (ht : ∀ i, T (b i) - b i ∈ Fgt b w (w i))
    (p : ι → Prop) : LinearMap.det (1 + (T - 1) * proj b p) = 1 := by
  classical
  obtain ⟨hu, hg⟩ := upper_gr b w (1 + (T - 1) * proj b p) (by
    intro i
    rw [LinearMap.add_apply, Module.End.one_apply, Module.End.mul_apply, proj_basis]
    split
    · simpa only [LinearMap.sub_apply, Module.End.one_apply, add_sub_cancel_left] using ht i
    · simp)
  rw [← hu.det_gr, hg, map_one]

attribute [local instance] normedRing normedAlgebra completeSpace

private theorem truncate [FiniteDimensional ℂ L] (X : L) (N : ℕ)
    (hn : (LieAlgebra.ad ℂ L X) ^ N = 0) :
    expAd L X = ∑ n ∈ Finset.range (N + 1), (n.factorial : ℂ)⁻¹ • (LieAlgebra.ad ℂ L X) ^ n := by
  rw [expAd_eq, ← (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (LieAlgebra.ad ℂ L X)).tsum_eq]
  apply tsum_eq_sum
  intro n hn'
  simp only [Finset.mem_range, not_lt] at hn'
  rw [pow_eq_zero_of_le (show N ≤ n by omega) hn, smul_zero]

end PositiveAdjoint

open PositiveAdjoint

/-- The exponential of a strictly positive adjoint operator is polynomial and
unitriangular, with the same determinant after selecting any set of columns. -/
theorem positiveAdjointExp (L : Type u) [LieRing L] [LieAlgebra ℂ L]
    [FiniteDimensional ℂ L] (ι : Type v) [Fintype ι] : PositiveAdjointExpStatement L ι := by
  intro b w hg X hx D T
  have hd (c : ℝ) (y : L) (hy : y ∈ Fge b w c) : D y ∈ Fgt b w c := by
    have h := hg.lie_mem_fgt_left hx hy
    rw [zero_add] at h
    exact h
  have hn := pow_zero_of_strict b w D (fun i => hd _ _ (basis_mem_supp b le_rfl))
  have he := PositiveAdjoint.truncate X _ hn
  have hs (c : ℝ) (y : L) (hy : y ∈ Fge b w c) : T y - y ∈ Fgt b w c := by
    have hp (n : ℕ) : (D ^ (n + 1)) y ∈ Fgt b w c := by
      induction n with
      | zero => simpa using hd c y hy
      | succ n ih =>
        rw [pow_succ', Module.End.mul_apply]
        exact hd _ _ (supp_mono b (fun _ hi => le_of_lt hi) ih)
    dsimp only [T]
    rw [he, Finset.sum_range_succ']
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, LinearMap.add_apply,
      Module.End.one_apply, add_sub_cancel_right, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ (fun n _ => Submodule.smul_mem _ _ (hp n))
  have ht (i) := hs (w i) (b i) (basis_mem_supp b le_rfl)
  obtain ⟨hu, hgr⟩ := upper_gr b w T ht
  refine ⟨hn, he, ?_, hs, hu, hgr, select_det b w T ht⟩
  intro S hS y hy
  have hp (n : ℕ) : (D ^ n) y ∈ S := by
    induction n with
    | zero => simpa using hy
    | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hS _ ih
  dsimp only [T]
  rw [he, LinearMap.sum_apply]
  exact S.sum_mem fun n _ => S.smul_mem _ (hp n)

end Langlands.RealReductive
