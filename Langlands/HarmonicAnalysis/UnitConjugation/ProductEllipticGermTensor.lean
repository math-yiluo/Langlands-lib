import Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor

/-! # Replacing coordinate functionals on finite sums of product tests -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter

universe u v w

section Contraction

variable {ι : Type u} [Fintype ι] {J : Type v} {V : ι → Type w}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

private theorem apply_sum_contraction [DecidableEq ι] (s : Finset J)
    (c : J → ℂ) (v : J → ∀ i, V i) (L : ∀ i, V i →ₗ[ℂ] ℂ)
    (i : ι) (M : V i →ₗ[ℂ] ℂ) :
    M (∑ j ∈ s, (c j * ∏ l ∈ (Finset.univ : Finset ι).erase i, L l (v j l)) • v j i) =
      ∑ j ∈ s, c j * ∏ l, (Function.update L i M) l (v j l) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, ← Finset.mul_prod_erase Finset.univ
    (fun l => (Function.update L i M) l (v j l)) (Finset.mem_univ i),
    Function.update_self]
  have hprod :
      (∏ l ∈ (Finset.univ : Finset ι).erase i, (Function.update L i M) l (v j l)) =
        ∏ l ∈ (Finset.univ : Finset ι).erase i, L l (v j l) := by
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hprod, mul_assoc, mul_comm _ (M (v j i))]

end Contraction

/-- Suppose a tail of pairs of coordinate functionals determines a signed comparison
of two limiting functionals in each coordinate. Then matching finite sums of products
on a rectangular tail imply the product of those signed comparisons. -/
theorem sum_prod_functionals_eq_of_rectangular_tail {ι : Type u} [Fintype ι]
    {V W : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {J L : Type w} (s : Finset J) (r : Finset L) (c : J → ℂ) (d : L → ℂ)
    (v : J → ∀ i, V i) (w : L → ∀ i, W i)
    (P : ∀ i, ℕ → V i →ₗ[ℂ] ℂ) (Q : ∀ i, ℕ → W i →ₗ[ℂ] ℂ)
    (E : ∀ i, V i →ₗ[ℂ] ℂ) (F : ∀ i, W i →ₗ[ℂ] ℂ) (sign : ι → ℂ)
    (hfactor : ∀ i (x : V i) (y : W i),
      (∀ᶠ k in atTop, P i k x = Q i k y) → E i x = sign i * F i y)
    (N : ι → ℕ) (hprod : ∀ k : ι → ℕ, (∀ i, N i ≤ k i) →
      (∑ j ∈ s, c j * ∏ i, P i (k i) (v j i)) = ∑ j ∈ r, d j * ∏ i, Q i (k i) (w j i)) :
    (∑ j ∈ s, c j * ∏ i, E i (v j i)) = (∏ i, sign i) * (∑ j ∈ r, d j * ∏ i, F i (w j i)) := by
  classical
  let P' (S : Finset ι) (k : ι → ℕ) (i : ι) := if i ∈ S then E i else P i (k i)
  let Q' (S : Finset ι) (k : ι → ℕ) (i : ι) := if i ∈ S then F i else Q i (k i)
  suffices hh : ∀ (S : Finset ι) (k : ι → ℕ), (∀ i, N i ≤ k i) →
      (∑ j ∈ s, c j * ∏ i, P' S k i (v j i)) =
        (∏ i ∈ S, sign i) * ∑ j ∈ r, d j * ∏ i, Q' S k i (w j i) by
    simpa [P', Q'] using hh Finset.univ N (fun _ => le_rfl)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro k hk
    simpa [P', Q'] using hprod k hk
  | @insert i S hi ih =>
    intro k hk
    let b := ∏ l ∈ S, sign l
    let x := ∑ j ∈ s, (c j * ∏ l ∈ (Finset.univ : Finset ι).erase i,
      P' S k l (v j l)) • v j i
    let y := ∑ j ∈ r, (d j * ∏ l ∈ (Finset.univ : Finset ι).erase i,
      Q' S k l (w j l)) • w j i
    have hP (n : ℕ) : Function.update (P' S k) i (P i n) = P' S (Function.update k i n) := by
      funext l
      by_cases hl : l = i
      · subst l
        simp [P', hi]
      · simp [P', Function.update_of_ne hl]
    have hQ (n : ℕ) : Function.update (Q' S k) i (Q i n) = Q' S (Function.update k i n) := by
      funext l
      by_cases hl : l = i
      · subst l
        simp [Q', hi]
      · simp [Q', Function.update_of_ne hl]
    have htail : ∀ᶠ n in atTop, P i n x = Q i n (b • y) := by
      filter_upwards [eventually_ge_atTop (N i)] with n hn
      have hk' (l : ι) : N l ≤ (Function.update k i n) l := by
        by_cases hl : l = i
        · simpa [hl] using hn
        · simpa [Function.update_of_ne hl] using hk l
      simp only [x, y, map_smul, smul_eq_mul, apply_sum_contraction, hP, hQ, b]
      exact ih (Function.update k i n) hk'
    have hE : Function.update (P' S k) i (E i) = P' (insert i S) k := by
      funext l
      by_cases hl : l = i
      · subst l
        simp [P']
      · simp [P', hl]
    have hF : Function.update (Q' S k) i (F i) = Q' (insert i S) k := by
      funext l
      by_cases hl : l = i
      · subst l
        simp [Q']
      · simp [Q', hl]
    have he := hfactor i x (b • y) htail
    simp only [x, y, map_smul, smul_eq_mul, apply_sum_contraction, hE, hF, b] at he
    rw [Finset.prod_insert hi, mul_assoc]
    exact he

end Langlands.HarmonicAnalysis.UnitConjugation
