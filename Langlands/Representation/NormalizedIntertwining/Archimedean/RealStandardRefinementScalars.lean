import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardRefinement

/-!
# Real normalizing factors under zero-twist standard refinement

Each inverted pair of coarse blocks contributes all pairs of their finer entries. The
pair L- and epsilon factors are products over the same list of tensor-product blocks.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric Langlands.LocalFactor.Archimedean

set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} (B : BlockShape N) (C : BlockRefinement B) (σ : Equiv.Perm (Fin B.length))

/-- A product over refined inversions can be grouped by the inverted pair of coarse blocks. -/
theorem prod_refinedPermutation_inversions {M : Type*} [CommMonoid M]
    (f : Fin (B.flatten C).length × Fin (B.flatten C).length → M) :
    ∏ kl ∈ permutationInversions (B.flatten C).length (refinedPermutation B C σ), f kl =
      ∏ ij ∈ permutationInversions B.length σ,
        ∏ p : Fin (C ij.1).length, ∏ q : Fin (C ij.2).length,
          f (B.flattenBlockEquiv C ⟨ij.1, p⟩, B.flattenBlockEquiv C ⟨ij.2, q⟩) := by
  rw [← Finset.prod_coe_sort (f := f), ← Finset.prod_coe_sort (s := permutationInversions B.length σ),
    ← Fintype.prod_equiv (refinedInversionEquiv B C σ)
      (fun p => f (refinedInversionEquiv B C σ p).val) (fun kl => f kl.val) (fun _ => rfl),
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun ij _ => ?_
  rw [Fintype.prod_prod_type]
  rfl

private theorem prod_map_flatMap {α β M : Type*} [Monoid M]
    (u : List α) (g : α → List β) (f : β → M) :
    ((u.flatMap g).map f).prod = (u.map fun a => ((g a).map f).prod).prod := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, ih]

private theorem realPairBlocks_ofFn_prod {m n : ℕ} {M : Type*} [CommMonoid M]
    (x : Fin m → RealBlock) (y : Fin n → RealBlock) (f : RealBlock → M) :
    ((realPairBlocks (List.ofFn x) (List.ofFn y)).map f).prod =
      ∏ i : Fin m, ∏ j : Fin n, (((x i).tensor (y j)).map f).prod := by
  rw [realPairBlocks]
  simp_rw [prod_map_flatMap, List.map_ofFn, List.prod_ofFn, Function.comp_apply]

private theorem realPairBlocks_singleton (x y : RealBlock) : realPairBlocks [x] [y] = x.tensor y := by
  simp [realPairBlocks]

/-- Reciprocal real pair L-factors are multiplicative over all pairs of list entries. -/
theorem realPairLFactor_ofFn_denominator {m n : ℕ} (x : Fin m → RealBlock) (y : Fin n → RealBlock)
    (z : ℂ) :
    (realPairLFactor (List.ofFn x) (List.ofFn y)).denominator z =
      ∏ i : Fin m, ∏ j : Fin n, (realPairLFactor [x i] [y j]).denominator z := by
  simpa only [realPairLFactor, denominator_realLFactor, realPairBlocks_singleton] using
    realPairBlocks_ofFn_prod x y (fun d => d.lFactor.denominator z)

/-- The epsilon factors for a fixed character and measure are multiplicative over pairs of entries. -/
theorem realPairEpsilon_ofFn {m n : ℕ} (x : Fin m → RealBlock) (y : Fin n → RealBlock)
    (a : ℝˣ) (z : ℂ) :
    (realParameterSystem.pairEpsilon (List.ofFn x) (List.ofFn y) a z : ℂ) =
      ∏ i : Fin m, ∏ j : Fin n, (realParameterSystem.pairEpsilon [x i] [y j] a z : ℂ) := by
  have h : realParameterSystem.pairEpsilon (List.ofFn x) (List.ofFn y) a z =
        ∏ i : Fin m, ∏ j : Fin n, realParameterSystem.pairEpsilon [x i] [y j] a z := by
    simpa only [realParameterSystem, realPairEpsilon, realEpsilon, realPairBlocks_singleton] using
      realPairBlocks_ofFn_prod x y (fun d => d.epsilon a (NNReal.sqrt ‖(a : ℝ)‖₊)
        (NNReal.sqrt_pos.mpr (nnnorm_pos.mpr a.ne_zero)) z)
  simpa only [map_prod, Units.coeHom_apply] using congrArg (Units.coeHom ℂ) h

variable (x : ∀ i, Fin (C i).length → RealBlock) (s : Fin B.length → ℂ)

/-- The parameter of a refined block consists of its single real standard entry. -/
def realRefinedListParameters : Fin (B.flatten C).length → List RealBlock :=
  fun k => [flattenBlockEntries B C x k]

private theorem refinedParameter_zero_apply (q : (i : Fin B.length) × Fin (C i).length) :
    refinedParameter B C (fun _ _ => 0) s (B.flattenBlockEquiv C q) = s q.1 := by
  simp only [refinedParameter, Equiv.symm_apply_apply, Complex.ofReal_zero, add_zero]

private theorem flattenBlockEntries_apply (q : (i : Fin B.length) × Fin (C i).length) :
    flattenBlockEntries B C x (B.flattenBlockEquiv C q) = x q.1 q.2 :=
  congrArg (fun p : (i : Fin B.length) × Fin (C i).length => x p.1 p.2)
    ((B.flattenBlockEquiv C).symm_apply_apply q)

set_option maxHeartbeats 600000 in
/-- The first cleared normalizing factor agrees under refinement into the list entries. -/
theorem normalizingNumerator_realStandardRefinement :
    normalizingNumerator realParameterSystem (refinedPermutation B C σ)
      (realRefinedListParameters B C x) (refinedParameter B C (fun _ _ => 0) s) =
      normalizingNumerator realParameterSystem σ (fun i => List.ofFn (x i)) s := by
  unfold normalizingNumerator realRefinedListParameters
  rw [prod_refinedPermutation_inversions B C σ]
  refine Finset.prod_congr rfl fun ij _ => ?_
  simp only [List.map_ofFn, List.map_cons, List.map_nil, flattenBlockEntries_apply B C x,
    refinedParameter_zero_apply]
  exact (realPairLFactor_ofFn_denominator (x ij.1) (realParameterSystem.dual ∘ x ij.2) _).symm

/-- The other cleared normalizing factor agrees under refinement into the list entries. -/
theorem normalizingDenominator_realStandardRefinement (a : ℝˣ) :
    normalizingDenominator realParameterSystem (refinedPermutation B C σ)
      (realRefinedListParameters B C x) a (refinedParameter B C (fun _ _ => 0) s) =
      normalizingDenominator realParameterSystem σ (fun i => List.ofFn (x i)) a s := by
  unfold normalizingDenominator realRefinedListParameters
  rw [prod_refinedPermutation_inversions B C σ]
  refine Finset.prod_congr rfl fun ij _ => ?_
  simp only [List.map_ofFn, List.map_cons, List.map_nil, flattenBlockEntries_apply B C x,
    refinedParameter_zero_apply, Finset.prod_mul_distrib]
  rw [realPairEpsilon_ofFn, show realParameterSystem.pairL = realPairLFactor from rfl,
    realPairLFactor_ofFn_denominator]
  rfl

end Langlands.NormalizedIntertwining.Archimedean
