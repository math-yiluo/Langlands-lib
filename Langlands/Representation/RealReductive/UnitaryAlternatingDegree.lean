import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-! # The minimum degree of a polynomial alternating in each block -/

open Function MvPolynomial
open scoped Classical

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} (r : ι → ℕ)

local notation "Coordinates" => (Σ i : ι, Fin (r i))

/-- Every transposition of two coordinates in one block negates the polynomial. -/
def IsBlockAlternating (P : MvPolynomial Coordinates ℝ) : Prop :=
  ∀ i (k l : Fin (r i)), k ≠ l →
    rename (Equiv.swap (⟨i, k⟩ : Coordinates) ⟨i, l⟩) P = -P

/-- The sum of the triangular degrees of the individual Vandermondes. -/
def blockVandermondeDegree [Fintype ι] : ℕ :=
  ∑ i : ι, ∑ k : Fin (r i), k.val

private theorem embDomain_swap_of_exponents_eq {α : Type*} [DecidableEq α] {a b : α}
    {d : α →₀ ℕ} (he : d a = d b) : d.embDomain (Equiv.swap a b).toEmbedding = d := by
  let e := Equiv.swap a b
  ext c
  obtain ⟨x, rfl⟩ := e.surjective c
  change (d.embDomain e.toEmbedding) (e.toEmbedding x) = d (e x)
  rw [Finsupp.embDomain_apply_self e.toEmbedding d x]
  rcases eq_or_ne x a with rfl | ha
  · simpa only [e, Equiv.swap_apply_left] using he
  rcases eq_or_ne x b with rfl | hb
  · simpa only [e, Equiv.swap_apply_right] using he.symm
  · rw [show e x = x from Equiv.swap_apply_of_ne_of_ne ha hb]

private theorem coeff_eq_zero_of_swap {α : Type*} [DecidableEq α] {P : MvPolynomial α ℝ}
    {a b : α} (h : rename (Equiv.swap a b) P = -P) {d : α →₀ ℕ} (he : d a = d b) :
    P.coeff d = 0 := by
  have hc := coeff_rename_embDomain (Equiv.swap a b).toEmbedding P d
  change (rename (Equiv.swap a b) P).coeff (d.embDomain (Equiv.swap a b).toEmbedding) =
    P.coeff d at hc
  rw [embDomain_swap_of_exponents_eq he, h, coeff_neg] at hc
  linarith

/-- In a nonzero monomial coefficient the exponents in each block are pairwise distinct. -/
theorem coeff_injective_of_isBlockAlternating {P : MvPolynomial Coordinates ℝ}
    (hP : IsBlockAlternating r P) {d : Coordinates →₀ ℕ} (hd : P.coeff d ≠ 0) (i : ι) :
    Injective (fun k : Fin (r i) => d ⟨i, k⟩) := by
  classical
  intro k l he
  by_contra hn
  exact hd (coeff_eq_zero_of_swap (hP i k l hn) he)

private theorem val_le_strictMono_fin {m : ℕ} (f : Fin m → ℕ) (hf : StrictMono f) (j : Fin m) :
    j.val ≤ f j := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ m =>
    induction j using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h := hf (Fin.castSucc_lt_succ_iff.mpr (le_refl k))
      change k.val ≤ f k.castSucc at ih
      change k.val + 1 ≤ f k.succ
      omega

private theorem sum_val_le_sum_injective {m : ℕ} (f : Fin m → ℕ) (hf : Injective f) :
    ∑ k : Fin m, k.val ≤ ∑ k : Fin m, f k := by
  let S := Finset.univ.image f
  have hcard : Fintype.card S = m := by
    rw [Fintype.card_coe, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  let e : Fin m ≃o S := Fintype.orderIsoFinOfCardEq _ hcard
  let asSubtype (k : Fin m) : S := ⟨f k, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩
  have hb : Bijective asSubtype := by
    refine ⟨fun _ _ h => hf (congrArg Subtype.val h), ?_⟩
    intro x
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp x.property
    exact ⟨j, Subtype.ext hj⟩
  calc
    ∑ k : Fin m, k.val ≤ ∑ k : Fin m, (e k).val :=
      Finset.sum_le_sum fun k _ => val_le_strictMono_fin _ e.strictMono k
    _ = ∑ x : S, x.val := Equiv.sum_comp e.toEquiv Subtype.val
    _ = ∑ k : Fin m, f k := (Equiv.sum_comp (Equiv.ofBijective asSubtype hb) Subtype.val).symm

private theorem blockVandermondeDegree_le_weight [Fintype ι] (d : Coordinates →₀ ℕ)
    (h : ∀ i, Injective (fun k : Fin (r i) => d ⟨i, k⟩)) :
    blockVandermondeDegree r ≤ d.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sigma]
  exact Finset.sum_le_sum fun i _ => sum_val_le_sum_injective _ (h i)

/-- Every nonzero polynomial alternating in the blocks has total degree at
least the degree of the product of the block Vandermondes. -/
theorem blockVandermondeDegree_le_totalDegree [Fintype ι] {P : MvPolynomial Coordinates ℝ}
    (hP : IsBlockAlternating r P) (h0 : P ≠ 0) :
    blockVandermondeDegree r ≤ P.totalDegree := by
  classical
  obtain ⟨d, hd⟩ : ∃ d : Coordinates →₀ ℕ, P.coeff d ≠ 0 := by
    contrapose! h0
    ext d
    simpa using h0 d
  exact (blockVandermondeDegree_le_weight r d (coeff_injective_of_isBlockAlternating r hP hd)).trans
    (le_totalDegree (mem_support_iff.mpr hd))

theorem eq_zero_of_isBlockAlternating_of_totalDegree_lt [Fintype ι]
    {P : MvPolynomial Coordinates ℝ} (hP : IsBlockAlternating r P)
    (hdeg : P.totalDegree < blockVandermondeDegree r) : P = 0 := by
  by_contra h0
  exact (not_le_of_gt hdeg) (blockVandermondeDegree_le_totalDegree r hP h0)

/-- A linear map alternating in the blocks vanishes on all polynomials of
degree below the block Vandermonde degree. -/
theorem linearMap_eq_zero_of_blockAlternating_of_totalDegree_lt [Fintype ι]
    {E : Type*} [AddCommGroup E] [Module ℝ E] (L : MvPolynomial Coordinates ℝ →ₗ[ℝ] E)
    (hL : ∀ i (k l : Fin (r i)), k ≠ l → ∀ P,
      L (rename (Equiv.swap (⟨i, k⟩ : Coordinates) ⟨i, l⟩) P) = -L P)
    {P : MvPolynomial Coordinates ℝ} (hdeg : P.totalDegree < blockVandermondeDegree r) :
    L P = 0 := by
  classical
  rw [P.as_sum, map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  have hsmall : (d.sum fun _ e => e) < blockVandermondeDegree r :=
    (le_totalDegree hd).trans_lt hdeg
  have hrepeat : ∃ (i : ι) (a b : Fin (r i)), a ≠ b ∧ d ⟨i, a⟩ = d ⟨i, b⟩ := by
    by_contra! h
    exact (not_le_of_gt hsmall) (blockVandermondeDegree_le_weight r d
      fun i a b hab => by by_contra! hne; exact h i a b hne hab)
  obtain ⟨i, a, b, hab, he⟩ := hrepeat
  let e := Equiv.swap (⟨i, a⟩ : Coordinates) ⟨i, b⟩
  have hfix : d.mapDomain e = d := by
    change d.mapDomain e.toEmbedding = d
    rw [← Finsupp.embDomain_eq_mapDomain e.toEmbedding]
    exact embDomain_swap_of_exponents_eq he
  have h := hL i a b hab (monomial d (P.coeff d))
  rw [rename_monomial, show d.mapDomain (Equiv.swap ⟨i, a⟩ ⟨i, b⟩) = d from hfix] at h
  apply (smul_eq_zero.mp ?_).resolve_left (show (2 : ℝ) ≠ 0 by norm_num)
  rw [two_smul]
  exact (congrArg (· + L (monomial d (P.coeff d))) h).trans (neg_add_cancel _)

end

end Langlands.RealReductive
