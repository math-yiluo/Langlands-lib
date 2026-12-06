import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor
import Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Scalar normalization for the complex singleton refinement -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.GeneralLinear.BlockShape Langlands.LocalFactor.Archimedean
open scoped NNReal

set_option backward.isDefEq.respectTransparency false

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

private theorem indexEquiv_symm_index (i : Fin B.length) (a : Fin (B.size i)) :
    B.indexEquiv.symm (B.index i a) = ⟨i, a⟩ :=
  B.indexEquiv.symm_apply_apply ⟨i, a⟩

private theorem lt_of_coordinateBlock_lt {p q : Fin N}
    (h : B.coordinateBlock p < B.coordinateBlock q) : p < q := by
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective p
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective q
  simp only [coordinateBlock, Equiv.symm_apply_apply] at h
  exact B.index_lt_index_of_block_lt h a b

/-- The inversions in the singleton refinement are exactly the pairs of coordinates over
an inversion of the block permutation. -/
theorem mem_singletonPermutation_inversions_iff (p q : Fin N) :
    (p, q) ∈ permutationInversions (singletons N).length (singletonPermutation B σ) ↔
      (B.coordinateBlock p, B.coordinateBlock q) ∈ permutationInversions B.length σ := by
  refine ⟨mem_permutationInversions_of_singletonPermutation B σ, fun h => ?_⟩
  have htarget (x : Fin N) :
      (permutedShape B σ).coordinateBlock ((singletonPermutation B σ) x) =
        σ (B.coordinateBlock x) := by
    have he := coordinateBlock_blockPermutation_inv B σ ((singletonPermutation B σ) x)
    simpa only [singletonPermutation, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
      Equiv.apply_symm_apply] using (congrArg σ he).symm
  rw [mem_permutationInversions_iff] at h ⊢
  refine ⟨lt_of_coordinateBlock_lt B h.1, lt_of_coordinateBlock_lt (permutedShape B σ) ?_⟩
  rw [htarget, htarget]
  exact h.2

/-- A product over the inversions of the singleton refinement groups into products over
the pairs of coordinates of the inverted blocks. -/
theorem prod_singletonPermutation_inversions {M : Type*} [CommMonoid M] (f : Fin N × Fin N → M) :
    ∏ pq ∈ permutationInversions (singletons N).length (singletonPermutation B σ), f pq =
      ∏ ij ∈ permutationInversions B.length σ,
        ∏ a : Fin (B.size ij.1), ∏ b : Fin (B.size ij.2), f (B.index ij.1 a, B.index ij.2 b) := by
  classical
  let Positions := Σ ij : Fin B.length × Fin B.length, Fin (B.size ij.1) × Fin (B.size ij.2)
  let regroup (pq : Fin N × Fin N) : Positions :=
    ⟨(B.coordinateBlock pq.1, B.coordinateBlock pq.2),
      (B.indexEquiv.symm pq.1).2, (B.indexEquiv.symm pq.2).2⟩
  let expand (d : Positions) : Fin N × Fin N :=
    (B.index d.1.1 d.2.1, B.index d.1.2 d.2.2)
  have hleft (pq : Fin N × Fin N) : expand (regroup pq) = pq := by
    exact Prod.ext (B.indexEquiv.apply_symm_apply pq.1) (B.indexEquiv.apply_symm_apply pq.2)
  have hright (d : Positions) : regroup (expand d) = d := by
    rcases d with ⟨⟨i, j⟩, ⟨a, b⟩⟩
    exact congrArg₂ (fun x y : B.Index => (⟨(x.1, y.1), (x.2, y.2)⟩ : Positions))
      (indexEquiv_symm_index B i a) (indexEquiv_symm_index B j b)
  simp_rw [← Finset.prod_product']
  rw [Finset.prod_sigma']
  refine Finset.prod_bij' (fun pq _ => regroup pq) (fun d _ => expand d)
    ?_ ?_ (fun pq _ => hleft pq) (fun d _ => hright d) ?_
  · intro pq hpq
    have h := (mem_singletonPermutation_inversions_iff B σ pq.1 pq.2).mp hpq
    exact Finset.mem_sigma.mpr ⟨h, by simp⟩
  · intro d hd
    refine (mem_singletonPermutation_inversions_iff B σ (expand d).1 (expand d).2).mpr ?_
    have he : (B.coordinateBlock (expand d).1, B.coordinateBlock (expand d).2) = d.1 :=
      congrArg Sigma.fst (hright d)
    rw [he]
    exact (Finset.mem_sigma.mp hd).1
  · intro pq _
    change f pq = f (expand (regroup pq))
    rw [hleft]

variable {m n : ℕ}

private theorem complexPairBlocks_ofFn_prod {M : Type*} [CommMonoid M]
    (x : Fin m → ComplexCharacterData) (y : Fin n → ComplexCharacterData)
    (f : ComplexCharacterData → M) :
    ((complexPairBlocks (List.ofFn x) (List.ofFn y)).map f).prod =
      ∏ i : Fin m, ∏ j : Fin n, f ((x i).mul (y j)) := by
  have hflat (xs : List ComplexCharacterData) :
      ((complexPairBlocks xs (List.ofFn y)).map f).prod =
        (xs.map (fun d => ((List.ofFn y).map (fun c => f (d.mul c))).prod)).prod := by
    induction xs with
    | nil => rfl
    | cons d ds ih =>
      change (((List.ofFn y).map d.mul ++ complexPairBlocks ds (List.ofFn y)).map f).prod = _
      rw [List.map_append, List.prod_append, ih, List.map_map]
      rfl
  rw [hflat]
  simp_rw [List.map_ofFn, List.prod_ofFn, Function.comp_apply]

private theorem complexPairLFactor_ofFn_denominator (x : Fin m → ComplexCharacterData)
    (y : Fin n → ComplexCharacterData) (z : ℂ) :
    (complexParameterSystem.pairL (List.ofFn x) ((List.ofFn y).map complexParameterSystem.dual)).denominator z =
      ∏ i : Fin m, ∏ j : Fin n,
        (complexParameterSystem.pairL [x i] [complexParameterSystem.dual (y j)]).denominator z := by
  change (complexPairLFactor (List.ofFn x) ((List.ofFn y).map ComplexCharacterData.inverse)).denominator z = _
  rw [complexPairLFactor, denominator_complexLFactor, List.map_ofFn]
  simpa only [Function.comp_apply, complexParameterSystem, complexPairLFactor, complexPairBlocks,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
    complexLFactor_singleton] using
    complexPairBlocks_ofFn_prod x (ComplexCharacterData.inverse ∘ y) (fun d => d.lFactor.denominator z)

private theorem complexPairEpsilon_ofFn (x : Fin m → ComplexCharacterData)
    (y : Fin n → ComplexCharacterData) (a : ℂˣ) (z : ℂ) :
    (complexParameterSystem.pairEpsilon (List.ofFn x) ((List.ofFn y).map complexParameterSystem.dual) a z : ℂ) =
      ∏ i : Fin m, ∏ j : Fin n,
        (complexParameterSystem.pairEpsilon [x i] [complexParameterSystem.dual (y j)] a z : ℂ) := by
  let c := ‖(a : ℂ)‖₊
  have hc : 0 < c := nnnorm_pos.mpr a.ne_zero
  have h : complexParameterSystem.pairEpsilon (List.ofFn x)
      ((List.ofFn y).map complexParameterSystem.dual) a z =
        ∏ i : Fin m, ∏ j : Fin n,
          complexParameterSystem.pairEpsilon [x i] [complexParameterSystem.dual (y j)] a z := by
    change complexEpsilon (complexPairBlocks (List.ofFn x) ((List.ofFn y).map
      ComplexCharacterData.inverse)) a c hc z = _
    rw [List.map_ofFn]
    simpa only [Function.comp_apply, complexEpsilon, complexParameterSystem, complexPairEpsilon,
      complexPairBlocks, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.append_nil, List.prod_cons, List.prod_nil, mul_one] using
      complexPairBlocks_ofFn_prod x (ComplexCharacterData.inverse ∘ y) (fun d => d.epsilon a c hc z)
  simpa only [map_prod, Units.coeHom_apply] using congrArg (Units.coeHom ℂ) h

/-- The data of the complex singleton refinement, obtained by attaching to each
coordinate the character in its position within its original block. -/
def complexSingletonParameters (d : ∀ i, Fin (B.size i) → ComplexCharacterData) :
    Fin (singletons N).length → List complexParameterSystem.Param := fun p =>
  [d (B.coordinateBlock p) (B.indexEquiv.symm p).2]

@[simp] theorem complexSingletonParameters_index (d : ∀ i, Fin (B.size i) → ComplexCharacterData)
    (i : Fin B.length) (a : Fin (B.size i)) :
    complexSingletonParameters B d (B.index i a) = [d i a] :=
  congrArg (fun p : B.Index => [d p.1 p.2]) (indexEquiv_symm_index B i a)

private theorem singletonParameter_index (s : Fin B.length → ℂ) (i : Fin B.length)
    (a : Fin (B.size i)) : singletonParameter B s (B.index i a) = s i :=
  congrArg (fun p : B.Index => s p.1) (indexEquiv_symm_index B i a)

/-- The numerator factor of the complex normalization is invariant under singleton refinement. -/
theorem normalizingNumerator_complexSingletonParameters
    (d : ∀ i, Fin (B.size i) → ComplexCharacterData) (s : Fin B.length → ℂ) :
    normalizingNumerator complexParameterSystem (singletonPermutation B σ)
      (complexSingletonParameters B d) (singletonParameter B s) =
      normalizingNumerator complexParameterSystem σ (fun i => List.ofFn (d i)) s := by
  unfold normalizingNumerator
  rw [prod_singletonPermutation_inversions B σ]
  apply Finset.prod_congr rfl
  intro ij _
  rw [complexPairLFactor_ofFn_denominator]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [complexSingletonParameters_index, singletonParameter_index, List.map_cons, List.map_nil]

/-- The denominator factor of the complex normalization is invariant under singleton refinement. -/
theorem normalizingDenominator_complexSingletonParameters
    (d : ∀ i, Fin (B.size i) → ComplexCharacterData) (a : ℂˣ) (s : Fin B.length → ℂ) :
    normalizingDenominator complexParameterSystem (singletonPermutation B σ)
      (complexSingletonParameters B d) a (singletonParameter B s) =
      normalizingDenominator complexParameterSystem σ (fun i => List.ofFn (d i)) a s := by
  unfold normalizingDenominator
  rw [prod_singletonPermutation_inversions B σ]
  apply Finset.prod_congr rfl
  intro ij _
  rw [complexPairLFactor_ofFn_denominator, complexPairEpsilon_ofFn, ← Finset.prod_mul_distrib]
  simp_rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [complexSingletonParameters_index, singletonParameter_index, List.map_cons, List.map_nil]

end Langlands.NormalizedIntertwining.Archimedean
