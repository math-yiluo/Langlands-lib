import Langlands.Geometry.FormalGroup.CartierSeriesEvaluation

/-! # Detection of a functional by its series evaluation -/

noncomputable section
set_option autoImplicit false
namespace Langlands.DieudonneCovectors
open WittCovector CartierSeries CartierSeries.Diagonal
universe u v
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

namespace CartierSeries.Diagonal

/-- The additive inclusion into position zero. -/
def atHead : C p k →+ Full p (C p k) where
  toFun := spike 0
  map_zero' := by apply Full.ext; intro j; simp
  map_add' a b := by
    have he (r : C p k) : spike 0 r = reverseWindow k 0 (WittVector.teichmuller p r) := by
      apply Full.ext
      intro j
      simp [reverseWindow_coeff]
    rw [he, he, he, ← map_add]
    apply Full.ext
    intro j
    rw [reverseWindow_coeff, reverseWindow_coeff, Nat.zero_sub, WittVector.add_coeff_zero]
    simp

private theorem cut_one_sum (a : ℕ → ℕ → k) (n : ℕ) :
    horizontal p a 1 n + vertical p a 1 n = block 0 (n+1)
      (fun j => if j = 0 then ∑ i ∈ Finset.range n, term p i (a i 0) else term p 0 (a 0 j)) := by
  have hh : horizontal p a 1 n = atHead (∑ i ∈ Finset.range n, term p i (a i 0)) := by
    rw [map_sum]
    unfold horizontal
    apply Finset.sum_congr rfl
    intro i _
    simp [ray, block, atHead]
  rw [hh, vertical_rows, Finset.sum_range_one]
  unfold block
  rw [Finset.sum_range_succ']
  simp only [zero_add, ite_true, Nat.succ_ne_zero, ite_false, Nat.add_comm 1]
  exact add_comm _ _

variable {a : ℕ → ℕ → k}

theorem cut_one_vanish (ha : Cut a 1) (hz : Expands p a 0) (i j : ℕ) : a i j = 0 := by
  obtain ⟨m, x, y, hm, hx, hy, he⟩ := hz
  have hr : ray p a m = ray p a 1 := by
    funext l t
    apply Full.ext
    intro n
    rw [ray_coeff p hm, ray_coeff p ha]
  have hc := hx.add hy
  unfold horizontal vertical at hc
  rw [hr, he] at hc
  change Converges (fun n => horizontal p a 1 n + vertical p a 1 n) 0 at hc
  obtain ⟨N, hN⟩ := hc.eventually j (exponent p i)
  specialize hN (N+i+j+1) (by omega)
  rw [cut_one_sum, block_coeff, ite_eq_left (by omega), Nat.sub_zero,
    Full.coeff_zero, CartierSeries.coeff_zero] at hN
  by_cases hj : j = 0
  · subst j
    rw [ite_eq_left rfl, coeff_sum, Finset.sum_eq_single i, coeff_term, ite_eq_left rfl] at hN
    · exact hN
    · intro l _ hl
      rw [coeff_term, ite_eq_right ((exponent_anti p).injective.ne hl.symm)]
    · intro hi
      exact False.elim (hi (Finset.mem_range.mpr (by omega)))
  · by_cases hi : i = 0
    · subst i
      rwa [ite_eq_right hj, coeff_term, ite_eq_left rfl] at hN
    · exact ha i j (by omega) (by omega)

end CartierSeries.Diagonal

namespace CartierDual
local notation "W" => WittVector p k
local notation "σ" => WittVector.frobeniusEquiv p k
local notation "E" => EventuallyZero p k k
local notation "CW" => Full p (C p k)
variable {M : Type v} [AddCommGroup M] [Module (WittVector p k) M]
local notation "D" => (M →ₗ[W] E)
variable (F : M →ₛₗ[(WittVector.frobeniusEquiv p k).toRingHom] M)
  (V : M →ₛₗ[(WittVector.frobeniusEquiv p k).symm.toRingHom] M)
  (h : ∀ x, F (V x) = p • x) (h' : ∀ x, V (F x) = p • x)
variable (hw : WittSumsStatement p k) (ht : ∀ x : M, ∃ n : ℕ, p ^ n • x = 0)
local notation "g" => seriesEval F V h h' hw ht

theorem seriesEval_detect (u : D) (hu : g u = 0) : u = 0 := by
  have hz (x : M) : Expands p (entry p k F V u x) 0 := by
    have he := seriesEval_expands F V h h' hw ht u x
    rw [hu] at he
    exact he
  have he (n : ℕ) (x : M) (hx : p ^ n • x = 0) (i j : ℕ) : entry p k F V u x i j = 0 := by
    induction n generalizing x i j with
    | zero => exact entry_vanish p k F V h h' u x 0 hx i j (Nat.zero_le _) (Nat.zero_le _)
    | succ n ih =>
      apply cut_one_vanish _ (hz x)
      intro l t hl ht'
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
      have hp : p ^ n • F (V x) = 0 := by rw [h, ← mul_smul, ← pow_succ, hx]
      have hlt := ih _ hp l t
      rw [entry_F p k F V h h', entry_V] at hlt
      exact eq_zero_of_pow_eq_zero hlt
  apply LinearMap.ext
  intro x
  obtain ⟨n, hn⟩ := ht x
  change u x = 0
  rw [← map_zero u]
  apply WittCovector.ext p k k
  intro i
  rw [← entry_self p k F V h, ← entry_self p k F V h, he n x hn,
    he 0 0 (smul_zero _)]

end CartierDual
end Langlands.DieudonneCovectors
