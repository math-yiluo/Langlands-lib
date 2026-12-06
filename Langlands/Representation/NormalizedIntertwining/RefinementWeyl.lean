import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Representation.NormalizedIntertwining.RefinementInversions

/-!
# Weyl representatives for refined block permutations

Moving whole blocks gives the same permutation of matrix coordinates before and
after refining the blocks.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

variable {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (σ : Equiv.Perm (Fin B.length))

/-- Number the inner blocks of the permuted coarse shape by their indices in the
permuted flattened shape. -/
def permutedFlattenBlockEquiv :
    ((i : Fin B.length) × Fin (S (σ⁻¹ i)).length) ≃ Fin (B.flatten S).length :=
  (Equiv.sigmaCongrLeft (β := fun j : Fin B.length => Fin (S j).length) σ.symm).trans
    ((B.flattenBlockEquiv S).trans (refinedPermutation B S σ))

/-- The permutation of the flattened blocks preserves the size of each moved
inner block. -/
theorem permutedFlattenBlockEquiv_size (q : (i : Fin B.length) × Fin (S (σ⁻¹ i)).length) :
    (S (σ⁻¹ q.1)).size q.2 =
      (permutedShape (B.flatten S) (refinedPermutation B S σ)).size
        (permutedFlattenBlockEquiv B S σ q) := by
  let τ := refinedPermutation B S σ
  change _ = (B.flatten S).size (τ⁻¹ (τ (B.flattenBlockEquiv S ⟨σ⁻¹ q.1, q.2⟩)))
  exact (B.flatten_size_flattenBlockEquiv S ⟨σ⁻¹ q.1, q.2⟩).symm.trans
    (congrArg (B.flatten S).size (τ.symm_apply_apply _).symm)

/-- The numbering of the inner blocks of the permuted coarse shape agrees with
flattening that shape and its permuted refinement. -/
theorem permutedFlattenBlockEquiv_val (q : (i : Fin B.length) × Fin (S (σ⁻¹ i)).length) :
    (permutedFlattenBlockEquiv B S σ q).val =
      ((permutedShape B σ).flattenBlockEquiv (permutedRefinement B S σ) q).val :=
  refinedPermutation_apply_val B S σ q.1 q.2

/-- Flattening the permuted shape gives the permutation of the flattened shape. -/
theorem permutedShape_flatten :
    (permutedShape B σ).flatten (permutedRefinement B S σ) =
      permutedShape (B.flatten S) (refinedPermutation B S σ) := by
  let E := (permutedShape B σ).flattenBlockEquiv (permutedRefinement B S σ)
  let E' := permutedFlattenBlockEquiv B S σ
  have hl : ((permutedShape B σ).flatten (permutedRefinement B S σ)).length =
      (B.flatten S).length := by
    simpa only [Fintype.card_fin] using Fintype.card_congr (E.symm.trans E')
  refine BlockShape.ext_of_size hl ?_
  intro i
  obtain ⟨q, rfl⟩ := E.surjective i
  have hq : Fin.cast hl (E q) = E' q := Fin.ext (permutedFlattenBlockEquiv_val B S σ q).symm
  exact ((permutedShape B σ).flatten_size_flattenBlockEquiv (permutedRefinement B S σ) q).trans
    ((permutedFlattenBlockEquiv_size B S σ q).trans (congrArg _ hq.symm))

/-- The coordinate of a refined block in the permuted shape is the coordinate
obtained by first including it in its permuted coarse block. -/
theorem permutedFlatten_index (i : Fin B.length) (a : Fin (S (σ⁻¹ i)).length)
    (x : Fin ((S (σ⁻¹ i)).size a)) :
    (permutedShape B σ).index i ((S (σ⁻¹ i)).index a x) =
      (permutedShape (B.flatten S) (refinedPermutation B S σ)).index
        (permutedFlattenBlockEquiv B S σ ⟨i, a⟩)
        (Fin.cast (permutedFlattenBlockEquiv_size B S σ ⟨i, a⟩) x) := by
  apply BlockShape.index_index_eq_of_lex
  intro q q' h
  let e := (permutedShape B σ).flattenBlockEquiv (permutedRefinement B S σ)
  have hlt : (e q).val < (e q').val :=
    ((permutedShape B σ).flattenBlockEquiv_lt_iff (permutedRefinement B S σ) q q').mpr h
  calc
    (permutedFlattenBlockEquiv B S σ q).val = (e q).val :=
      permutedFlattenBlockEquiv_val B S σ q
    _ < (e q').val := hlt
    _ = (permutedFlattenBlockEquiv B S σ q').val :=
      (permutedFlattenBlockEquiv_val B S σ q').symm

/-- The coarse and flattened permutations induce the same permutation of matrix
coordinates. -/
theorem refined_blockPermutation :
    (B.flatten S).blockPermutation (refinedPermutation B S σ)⁻¹ =
      B.blockPermutation σ⁻¹ := by
  let D := B.flatten S
  let τ := refinedPermutation B S σ
  let E := permutedFlattenBlockEquiv B S σ
  apply Equiv.ext
  intro z
  obtain ⟨⟨j, y⟩, rfl⟩ := B.indexEquiv.surjective z
  obtain ⟨i, rfl⟩ := σ.symm.surjective j
  obtain ⟨⟨a, x⟩, rfl⟩ := (S (σ⁻¹ i)).indexEquiv.surjective y
  change D.blockPermutation τ⁻¹ (B.index (σ⁻¹ i) ((S (σ⁻¹ i)).index a x)) =
    B.blockPermutation σ⁻¹ (B.index (σ⁻¹ i) ((S (σ⁻¹ i)).index a x))
  rw [B.blockPermutation_index, B.index_index_eq_flatten S ⟨σ⁻¹ i, a⟩ x]
  have hi : B.flattenBlockEquiv S ⟨σ⁻¹ i, a⟩ = τ⁻¹ (E ⟨i, a⟩) :=
    (τ.symm_apply_apply _).symm
  have hcoord : D.index (B.flattenBlockEquiv S ⟨σ⁻¹ i, a⟩)
      (Fin.cast (B.flatten_size_flattenBlockEquiv S ⟨σ⁻¹ i, a⟩).symm x) =
      D.index (τ⁻¹ (E ⟨i, a⟩)) (Fin.cast (permutedFlattenBlockEquiv_size B S σ ⟨i, a⟩) x) := by
    apply congrArg D.indexEquiv
    exact Sigma.ext hi ((Fin.heq_ext_iff (congrArg D.size hi)).mpr rfl)
  rw [hcoord]
  exact (D.blockPermutation_index τ⁻¹ (E ⟨i, a⟩) _).trans (permutedFlatten_index B S σ i a x).symm

/-- The two permutations have identical Tits representatives in `GL_N(F)`. -/
theorem refined_weylRepresentative {p : ℕ} [Fact p.Prime] (F : PadicField p) :
    weylRepresentative (F := F) (B.flatten S) (refinedPermutation B S σ) =
      weylRepresentative (F := F) B σ :=
  congrArg (titsLift F) (refined_blockPermutation B S σ)

end Langlands.NormalizedIntertwining
