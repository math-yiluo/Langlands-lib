import Langlands.Representation.NormalizedIntertwining.RefinedIntertwiningAtPoint

/-!
# Inversions of refined block permutations

Each coarse inversion gives all pairs of refined blocks across those two blocks.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

variable {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (σ : Equiv.Perm (Fin B.length))

/-- In the permuted coarse shape, the rank of the block at `i` is the rank of the
original block at `σ⁻¹ i`, so its refinement is `S (σ⁻¹ i)`. -/
abbrev permutedRefinement : BlockRefinement (permutedShape B σ) :=
  fun i => S (σ⁻¹ i)

/-- A refined block in original block `σ⁻¹ i` moves to the same inner position
in the target block `i`. -/
theorem refinedPermutation_apply_val (i : Fin B.length) (a : Fin (S (σ⁻¹ i)).length) :
    (refinedPermutation B S σ (B.flattenBlockEquiv S ⟨σ⁻¹ i, a⟩)).val =
      ((permutedShape B σ).flattenBlockEquiv (permutedRefinement B S σ) ⟨i, a⟩).val := by
  let e := Equiv.sigmaCongrLeft (β := fun j : Fin B.length => Fin (S j).length) σ.symm
  have he : e ⟨i, a⟩ = ⟨σ⁻¹ i, a⟩ := rfl
  change (((permutedShape B σ).flattenBlockEquiv (permutedRefinement B S σ))
    (e.symm ((B.flattenBlockEquiv S).symm (B.flattenBlockEquiv S ⟨σ⁻¹ i, a⟩)))).val = _
  rw [(B.flattenBlockEquiv S).symm_apply_apply, ← he, e.symm_apply_apply]
  rfl

/-- A pair of flattened blocks is inverted precisely when their outer blocks are
an inversion of the coarse permutation. -/
theorem mem_refinedPermutationInversions_iff
    (q q' : (i : Fin B.length) × Fin (S i).length) :
    (B.flattenBlockEquiv S q, B.flattenBlockEquiv S q') ∈
        permutationInversions (B.flatten S).length (refinedPermutation B S σ) ↔
      (q.1, q'.1) ∈ permutationInversions B.length σ := by
  let e := Equiv.sigmaCongrLeft (β := fun j : Fin B.length => Fin (S j).length) σ.symm
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective q
  obtain ⟨⟨j, b⟩, rfl⟩ := e.surjective q'
  change (B.flattenBlockEquiv S ⟨σ⁻¹ i, a⟩, B.flattenBlockEquiv S ⟨σ⁻¹ j, b⟩) ∈ _ ↔
    (σ⁻¹ i, σ⁻¹ j) ∈ _
  simp only [mem_permutationInversions_iff, B.flattenBlockEquiv_lt_iff]
  rw [show refinedPermutation B S σ (B.flattenBlockEquiv S ⟨σ⁻¹ j, b⟩) <
      refinedPermutation B S σ (B.flattenBlockEquiv S ⟨σ⁻¹ i, a⟩) ↔
      j < i ∨ (j = i ∧ b.val < a.val) by
    change (refinedPermutation B S σ (B.flattenBlockEquiv S ⟨σ⁻¹ j, b⟩)).val <
      (refinedPermutation B S σ (B.flattenBlockEquiv S ⟨σ⁻¹ i, a⟩)).val ↔ _
    rw [refinedPermutation_apply_val, refinedPermutation_apply_val]
    exact (permutedShape B σ).flattenBlockEquiv_lt_iff (permutedRefinement B S σ) _ _]
  have hσ (k : Fin B.length) : σ (σ⁻¹ k) = k := σ.apply_symm_apply k
  rw [hσ j, hσ i]
  by_cases hij : i = j
  · subst j
    simp only [lt_irrefl, true_and, false_or, false_and, iff_false]
    exact fun h => lt_asymm h.1 h.2
  · simp [hij, Ne.symm hij]

/-- An inversion of the refined permutation consists of a coarse inversion and
one refined block from each of its two outer blocks. -/
def refinedInversionEquiv :
    (Σ ij : ↥(permutationInversions B.length σ),
      Fin (S ij.val.1).length × Fin (S ij.val.2).length) ≃
        ↥(permutationInversions (B.flatten S).length (refinedPermutation B S σ)) :=
  let e := B.flattenBlockEquiv S
  let Inner := fun ij : Fin B.length × Fin B.length => Fin (S ij.1).length × Fin (S ij.2).length
  let pairBlocks : (Σ ij, Inner ij) ≃
      ((i : Fin B.length) × Fin (S i).length) × ((i : Fin B.length) × Fin (S i).length) :=
    { toFun := fun ⟨(i, j), (a, b)⟩ => (⟨i, a⟩, ⟨j, b⟩)
      invFun := fun (⟨i, a⟩, ⟨j, b⟩) => ⟨(i, j), (a, b)⟩
      left_inv := by rintro ⟨⟨i, j⟩, a, b⟩; rfl
      right_inv := by rintro ⟨⟨i, a⟩, ⟨j, b⟩⟩; rfl }
  (Equiv.subtypeSigmaEquiv Inner (· ∈ permutationInversions B.length σ)).symm.trans <|
    (pairBlocks.trans (e.prodCongr e)).subtypeEquiv fun ⟨(i, j), (a, b)⟩ =>
      (mem_refinedPermutationInversions_iff B S σ ⟨i, a⟩ ⟨j, b⟩).symm

/-- Refining the parameters repeats each coarse parameter and adds the inner
exponent corresponding to that refined block. -/
abbrev refinedParameter (v : ∀ i, Fin (S i).length → ℝ) (s : Fin B.length → ℂ) :
    Fin (B.flatten S).length → ℂ := fun k =>
  let q := (B.flattenBlockEquiv S).symm k
  s q.1 + (v q.1 q.2 : ℂ)

/-- A sufficiently far coarse convergence chamber maps inside any given refined
convergence chamber for permutations of whole blocks. -/
theorem exists_refinedChamber_bound (v : ∀ i, Fin (S i).length → ℝ) (c : ℝ) :
    ∃ c' : ℝ, ∀ s : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, c' < (s ij.1 - s ij.2).re) →
      ∀ kl ∈ permutationInversions (B.flatten S).length (refinedPermutation B S σ),
        c < (refinedParameter B S v s kl.1 - refinedParameter B S v s kl.2).re := by
  let e := B.flattenBlockEquiv S
  let shift (k : Fin (B.flatten S).length) : ℝ := v (e.symm k).1 (e.symm k).2
  let C := ∑ k, |shift k|
  have hC (k : Fin (B.flatten S).length) : |shift k| ≤ C :=
    Finset.single_le_sum (f := fun h => |shift h|) (fun h _ => abs_nonneg (shift h))
      (Finset.mem_univ k)
  refine ⟨c + C + C, ?_⟩
  intro s h kl hkl
  have hcoarse := (mem_refinedPermutationInversions_iff B S σ
      (e.symm kl.1) (e.symm kl.2)).mp (by
    change (e (e.symm kl.1), e (e.symm kl.2)) ∈ _
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact hkl)
  have hbound := h _ hcoarse
  change c < (s (e.symm kl.1).1 + (shift kl.1 : ℂ) -
    (s (e.symm kl.2).1 + (shift kl.2 : ℂ))).re
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re] at hbound ⊢
  linarith [hC kl.1, hC kl.2, neg_abs_le (shift kl.1), le_abs_self (shift kl.2)]

end Langlands.NormalizedIntertwining
