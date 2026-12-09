import Langlands.Representation.NormalizedIntertwining.BlockDiagonalGeometry
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalMatrices
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor

/-! # Permutations within the blocks of a refinement -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric
open private index_eq_of_shape_eq titsLift_blockPermOf from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointReversalMatrices

variable {N : ℕ} (B : BlockShape N) (R : BlockRefinement B)
  (σ : ∀ i, Equiv.Perm (Fin (R i).length))

/-- The permutation of the concatenated refinement that applies an inner
permutation in each outer block. -/
def internalRefinementPermutation : Equiv.Perm (Fin (B.flatten R).length) :=
  blockDiagonalPermutation B R σ

@[simp] theorem internalRefinementPermutation_apply (i : Fin B.length) (j : Fin (R i).length) :
    internalRefinementPermutation B R σ (B.flattenBlockEquiv R ⟨i, j⟩) =
      B.flattenBlockEquiv R ⟨i, σ i j⟩ :=
  blockDiagonalPermutation_apply B R σ ⟨i, j⟩

@[simp] theorem internalRefinementPermutation_inv :
    (internalRefinementPermutation B R σ)⁻¹ = internalRefinementPermutation B R (fun i => (σ i)⁻¹) :=
  blockDiagonal_inv B R σ

/-- The permuted fine shape is obtained by separately permuting the refinements. -/
theorem permute_flatten_internalRefinementPermutation :
    (B.flatten R).permute (internalRefinementPermutation B R σ) =
      B.flatten (fun i => (R i).permute (σ i)) := by
  refine BlockShape.ext_of_size rfl ?_
  intro j
  obtain ⟨⟨i, p⟩, rfl⟩ := (B.flattenBlockEquiv R).surjective j
  change (B.flatten R).size (internalRefinementPermutation B R σ (B.flattenBlockEquiv R ⟨i, p⟩)) =
    (B.flatten (fun i => (R i).permute (σ i))).size
      (B.flattenBlockEquiv (fun i => (R i).permute (σ i)) ⟨i, p⟩)
  rw [internalRefinementPermutation_apply, B.flatten_size_flattenBlockEquiv,
    B.flatten_size_flattenBlockEquiv]
  rfl

/-- The permutation of matrix coordinates is block diagonal, with the
permutations of matrix coordinates of the refinements as its components. -/
theorem blockPermutation_internalRefinementPermutation :
    (B.flatten R).blockPermutation (internalRefinementPermutation B R σ) =
      blockPermOf B (fun i => (R i).blockPermutation (σ i)) := by
  let R' : BlockRefinement B := fun i => (R i).permute (σ i)
  let u := internalRefinementPermutation B R σ
  have hshape : (B.flatten R).permute u = B.flatten R' :=
    permute_flatten_internalRefinementPermutation B R σ
  apply Equiv.symm_bijective.injective
  apply Equiv.ext
  intro x
  obtain ⟨⟨i, y⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, a⟩, rfl⟩ := (R' i).indexEquiv.surjective y
  change ((B.flatten R).blockPermutation u).symm (B.index i ((R' i).index j a)) =
    (blockPermOf B (fun i => (R i).blockPermutation (σ i))).symm (B.index i ((R' i).index j a))
  have hlocal : (blockPermOf B (fun i => (R i).blockPermutation (σ i))).symm
      (B.index i ((R' i).index j a)) = B.index i ((R i).index (σ i j) a) := by
    rw [Equiv.symm_apply_eq, blockPermOf_index]
    exact congrArg (B.index i) ((R i).blockPermutation_index (σ i)
      (j : Fin (R i).length) a).symm
  rw [hlocal]
  let p := B.flattenBlockEquiv R ⟨i, j⟩
  have hp : u p = B.flattenBlockEquiv R ⟨i, σ i j⟩ := internalRefinementPermutation_apply B R σ i j
  have hsize : (R' i).size j = (B.flatten R).size (u p) := by
    rw [hp, B.flatten_size_flattenBlockEquiv]
    rfl
  let b := Fin.cast hsize a
  have htarget : B.index i ((R' i).index j a) = ((B.flatten R).permute u).index p b := by
    refine (B.index_index_eq_flatten R' ⟨i, j⟩ a).trans ?_
    exact index_eq_of_shape_eq hshape.symm rfl rfl
  rw [htarget, BlockShape.blockPermutation_symm_index]
  refine Eq.trans ?_ (B.index_index_eq_flatten R ⟨i, σ i j⟩ a).symm
  exact index_eq_of_shape_eq (B := B.flatten R) (D := B.flatten R) rfl (congrArg Fin.val hp) rfl

/-- The signed Weyl representative of the internal shuffle is the coarse
Levi embedding of the signed representatives of the inner shuffles. -/
theorem weylRepresentative_internalRefinementPermutation (F : Type) [RCLike F] :
    weylRepresentative F (B.flatten R) (internalRefinementPermutation B R σ) =
      B.leviEmbedding F (fun i => weylRepresentative F (R i) (σ i)) := by
  unfold weylRepresentative
  rw [internalRefinementPermutation_inv, blockPermutation_internalRefinementPermutation]
  exact titsLift_blockPermOf B _

/-- A product over the inversions of an internal permutation splits
as the product over the inversions in each refinement. -/
theorem prod_internalRefinementPermutation_inversions {M : Type*} [CommMonoid M]
    (f : Fin (B.flatten R).length × Fin (B.flatten R).length → M) :
    ∏ q ∈ permutationInversions _ (internalRefinementPermutation B R σ), f q =
      ∏ i, ∏ ab ∈ permutationInversions _ (σ i),
        f (B.flattenBlockEquiv R ⟨i, ab.1⟩, B.flattenBlockEquiv R ⟨i, ab.2⟩) :=
  prod_blockDiagonal_inversions B R σ f

/-- The normalizing numerator and denominator for a permutation supported
within a refinement are the products of the inner factors. -/
def InternalRefinementScalarFactorsStatement : Prop :=
  ∀ (F : Type) [RCLike F] [MeasurableSpace F] (S : ParameterSystem F) (a : Fˣ)
    (N : ℕ) (B : BlockShape N) (R : BlockRefinement B) (σ : ∀ i, Equiv.Perm (Fin (R i).length))
    (d : ∀ i, Fin (R i).length → List S.Param) (v : ∀ i, Fin (R i).length → ℂ) (s : Fin B.length → ℂ),
    let θ (p : Fin (B.flatten R).length) :=
      let q := (B.flattenBlockEquiv R).symm p
      v q.1 q.2 + s q.1
    let D (p : Fin (B.flatten R).length) :=
      let q := (B.flattenBlockEquiv R).symm p
      d q.1 q.2
    (normalizingNumerator S (internalRefinementPermutation B R σ) D θ =
      ∏ i, normalizingNumerator S (σ i) (d i) (v i)) ∧
    (normalizingDenominator S (internalRefinementPermutation B R σ) D a θ =
      ∏ i, normalizingDenominator S (σ i) (d i) a (v i))

theorem internalRefinementScalarFactors : InternalRefinementScalarFactorsStatement := by
  intro F _ _ S a N B R σ d v s θ D
  have hθ (i : Fin B.length) (j : Fin (R i).length) :
      θ (B.flattenBlockEquiv R ⟨i, j⟩) = v i j + s i := by
    dsimp only [θ]
    rw [Equiv.symm_apply_apply]
  have hD (i : Fin B.length) (j : Fin (R i).length) :
      D (B.flattenBlockEquiv R ⟨i, j⟩) = d i j := by
    dsimp only [D]
    rw [Equiv.symm_apply_apply]
  constructor
  · unfold normalizingNumerator
    rw [prod_internalRefinementPermutation_inversions]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun q _ => ?_
    rw [hD, hD, hθ, hθ, show 1 + (v i q.1 + s i) - (v i q.2 + s i) =
      1 + v i q.1 - v i q.2 by ring]
  · unfold normalizingDenominator
    rw [prod_internalRefinementPermutation_inversions]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun q _ => ?_
    rw [hD, hD, hθ, hθ, add_sub_add_right_eq_sub]

end Langlands.NormalizedIntertwining.Archimedean
