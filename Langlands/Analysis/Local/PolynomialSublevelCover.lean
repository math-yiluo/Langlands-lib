import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.LinearAlgebra.Lagrange

/-! # Small sublevels of a polynomial over an ultrametric field -/

noncomputable section

namespace Langlands.Analysis

open Finset Function Metric Polynomial Set

universe u

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

omit [IsUltrametricDist F] in
private theorem leadingCoeff_eq_sum_of_nodes [DecidableEq F] (p : F[X]) (hp : p ≠ 0)
    (s : Finset F) (hs : s.card = p.natDegree + 1) :
    p.leadingCoeff = ∑ x ∈ s, p.eval x * (∏ y ∈ s.erase x, (x - y))⁻¹ := by
  classical
  have hdeg : p.degree < s.card := by
    rw [degree_eq_natDegree hp, hs]
    exact_mod_cast Nat.lt_succ_self p.natDegree
  have hI := Lagrange.eq_interpolate (v := id) Function.injective_id.injOn hdeg
  have hCoeff := congrArg (fun q : F[X] => q.coeff p.natDegree) hI
  change p.leadingCoeff = _ at hCoeff
  rw [Lagrange.interpolate_apply, finsetSum_coeff] at hCoeff
  rw [hCoeff]
  apply Finset.sum_congr rfl
  intro x hx
  rw [coeff_C_mul]
  have hdegBasis := Lagrange.natDegree_basis (v := id) Function.injective_id.injOn hx
  have ht : (Lagrange.basis s id x).natDegree = p.natDegree := by
    simpa [hs] using hdegBasis
  rw [← ht, coeff_natDegree, Lagrange.leadingCoeff_basis Function.injective_id.injOn hx]
  rfl

private theorem leadingCoeff_le_of_separated_sublevel (p : F[X]) (hp : p ≠ 0)
    (ε r : ℝ) (hr : 0 < r) (s : Finset F) (hs : s.card = p.natDegree + 1)
    (hval : ∀ x ∈ s, ‖p.eval x‖ ≤ ε)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r < dist x y) :
    ‖p.leadingCoeff‖ ≤ ε / r ^ p.natDegree := by
  classical
  have hsne : s.Nonempty := card_pos.mp (by rw [hs]; exact Nat.succ_pos _)
  rw [leadingCoeff_eq_sum_of_nodes p hp s hs]
  obtain ⟨x, hx, hnorm⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hsne
    (fun x => p.eval x * (∏ y ∈ s.erase x, (x - y))⁻¹)
  have hprod : r ^ p.natDegree ≤ ‖∏ y ∈ s.erase x, (x - y)‖ := by
    rw [norm_prod]
    calc
      _ = ∏ _ ∈ s.erase x, r := by rw [prod_const, card_erase_of_mem hx, hs, Nat.add_sub_cancel]
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hr.le) (fun y hy => by
        rw [← dist_eq_norm]
        exact (hsep x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm).le)
  refine hnorm.trans ?_
  rw [norm_mul, norm_inv, div_eq_mul_inv]
  exact mul_le_mul (hval x hx) (inv_anti₀ (pow_pos hr _) hprod)
    (inv_nonneg.mpr (norm_nonneg _)) ((norm_nonneg _).trans (hval x hx))

/-- A sublevel strictly smaller than the leading coefficient times `r^degree`
can be covered by at most `degree` closed balls of radius `r`. -/
def PolynomialSublevelCoverStatement (F : Type u) [NormedField F] [IsUltrametricDist F] : Prop :=
  ∀ (p : F[X]), p ≠ 0 → ∀ (ε r : ℝ), 0 < r → ε < ‖p.leadingCoeff‖ * r ^ p.natDegree →
    ∃ s : Finset F, s.card ≤ p.natDegree ∧ {x | ‖p.eval x‖ ≤ ε} ⊆ ⋃ y ∈ s, closedBall y r

theorem polynomialSublevelCover : PolynomialSublevelCoverStatement F := by
  classical
  intro p hp ε r hr hε
  let V : Set F := {x | ‖p.eval x‖ ≤ ε}
  by_contra h
  have more (s : Finset F) (hs : s.card ≤ p.natDegree) :
      ∃ x ∈ V, ∀ y ∈ s, r < dist x y := by
    have hn : ¬ V ⊆ ⋃ y ∈ s, closedBall y r := fun hsub => h ⟨s, hs, hsub⟩
    obtain ⟨x, hx, hn⟩ := Set.not_subset.mp hn
    refine ⟨x, hx, fun y hy => lt_of_not_ge ?_⟩
    exact fun hdist => hn (mem_iUnion₂.mpr ⟨y, hy, hdist⟩)
  have separated (k : ℕ) (hk : k ≤ p.natDegree + 1) :
      ∃ s : Finset F, s.card = k ∧ (∀ x ∈ s, x ∈ V) ∧
        (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r < dist x y) := by
    induction k with
    | zero => exact ⟨∅, rfl, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨s, hcard, hV, hsep⟩ := ih (Nat.le_of_succ_le hk)
      have hsd : s.card ≤ p.natDegree := hcard ▸ Nat.le_of_succ_le_succ hk
      obtain ⟨x, hx, hxs⟩ := more s hsd
      have hn : x ∉ s := fun hx' => (not_lt_of_ge hr.le) (by simpa using hxs x hx')
      refine ⟨insert x s, by rw [card_insert_of_notMem hn, hcard], ?_, ?_⟩
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact hx
        · exact hV y hy
      · intro y hy z hz hne
        rcases mem_insert.mp hy with hyx | hy
        · subst y
          rcases mem_insert.mp hz with hzx | hz
          · exact (hne hzx.symm).elim
          · exact hxs z hz
        · rcases mem_insert.mp hz with hzx | hz
          · subst z
            rw [dist_comm]
            exact hxs y hy
          · exact hsep y hy z hz hne
  obtain ⟨s, hs, hsV, hsSep⟩ := separated _ le_rfl
  have H := leadingCoeff_le_of_separated_sublevel p hp ε r hr s hs hsV hsSep
  exact (not_lt_of_ge H) ((div_lt_iff₀ (pow_pos hr _)).2 hε)

end Langlands.Analysis
