import Langlands.Representation.NormalizedIntertwining.RefinementWeyl
import Langlands.Representation.NormalizedIntertwining.NormalizedTransport

/-!
# Refining a permuted block list

Refining the blocks of `σπ` gives the list obtained by moving the refined blocks of `π` by the
refined permutation `τ_σ` of `σ`. This module records the heterogeneous equalities of blocks,
parameters and permutations behind this identification: the refined permutation of `ρ` on the
permuted list corresponds to `τ_{ρσ} τ_σ⁻¹`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

universe uF uV

variable {N : ℕ} (B : BlockShape N) (S : BlockRefinement B) (σ : Equiv.Perm (Fin B.length))

/-- Refining the permuted shape gives as many blocks as refining the shape. -/
theorem permutedFlatten_length :
    ((permutedShape B σ).flatten (permutedRefinement B S σ)).length = (B.flatten S).length :=
  (congrArg BlockShape.length (permutedShape_flatten B S σ)).trans rfl

/-- The refined block at position `k` of the refined permuted list is the refined block of `B`
that `τ_σ` moves to position `k`: inner block `a` of the outer block `σ⁻¹ i`. -/
theorem permutedFlatten_index_match (k : Fin ((permutedShape B σ).flatten
      (permutedRefinement B S σ)).length) :
    (B.flattenBlockEquiv S).symm
        ((refinedPermutation B S σ).symm (Fin.cast (permutedFlatten_length B S σ) k)) =
      ⟨σ⁻¹ (((permutedShape B σ).flattenBlockEquiv (permutedRefinement B S σ)).symm k).1,
        (((permutedShape B σ).flattenBlockEquiv (permutedRefinement B S σ)).symm k).2⟩ := by
  obtain ⟨q, rfl⟩ := ((permutedShape B σ).flattenBlockEquiv (permutedRefinement B S σ)).surjective k
  have hq : Fin.cast (permutedFlatten_length B S σ)
      ((permutedShape B σ).flattenBlockEquiv (permutedRefinement B S σ) q) =
      permutedFlattenBlockEquiv B S σ q :=
    Fin.ext (permutedFlattenBlockEquiv_val B S σ q).symm
  calc
    _ = (B.flattenBlockEquiv S).symm
        ((refinedPermutation B S σ).symm (permutedFlattenBlockEquiv B S σ q)) :=
      congrArg (fun z => (B.flattenBlockEquiv S).symm ((refinedPermutation B S σ).symm z)) hq
    _ = (B.flattenBlockEquiv S).symm (B.flattenBlockEquiv S ⟨σ⁻¹ q.1, q.2⟩) :=
      congrArg (B.flattenBlockEquiv S).symm ((refinedPermutation B S σ).symm_apply_apply _)
    _ = ⟨σ⁻¹ q.1, q.2⟩ := (B.flattenBlockEquiv S).symm_apply_apply _
    _ = _ := by
      rw [((permutedShape B σ).flattenBlockEquiv (permutedRefinement B S σ)).symm_apply_apply q]

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The flattened family of the permuted list is the flattened family moved by `τ_σ`. -/
theorem permutedFlatten_family_heq (δ : ∀ i, Blocks.{uF, uV} T (S i)) :
    HEq (Parabolic.flattenedSmoothFamily F T (permutedShape B σ) (permutedRefinement B S σ)
        (fun i => δ (σ⁻¹ i)))
      (permutedBlocks (refinedPermutation B S σ) (Parabolic.flattenedSmoothFamily F T B S δ)) := by
  apply heq_blocks_of_heq T (permutedShape_flatten B S σ)
  intro k
  let C (r : (i : Fin B.length) × Fin (S i).length) := δ r.1 r.2
  have hC (r r' : (i : Fin B.length) × Fin (S i).length) (h : r = r') :
      HEq (C r) (C r') := by
    cases h
    rfl
  exact hC _ _ (permutedFlatten_index_match B S σ k).symm

/-- The refined parameter of the permuted list is the refined parameter moved by `τ_σ`. -/
theorem permutedFlatten_parameter_heq (v : ∀ i, Fin (S i).length → ℝ) (s : Fin B.length → ℂ) :
    HEq (refinedParameter (permutedShape B σ) (permutedRefinement B S σ) (fun i => v (σ⁻¹ i))
        (permutedParameter σ s))
      (permutedParameter (refinedPermutation B S σ) (refinedParameter B S v s)) := by
  apply heq_parameter_of_eq (permutedFlatten_length B S σ)
  intro k
  let z (r : (i : Fin B.length) × Fin (S i).length) : ℂ := s r.1 + (v r.1 r.2 : ℂ)
  exact (congrArg z (permutedFlatten_index_match B S σ k)).trans rfl

/-- On the refined permuted list, the refined permutation of `ρ` is `τ_{ρσ} τ_σ⁻¹`. -/
theorem refinedPermutation_permuted_heq (ρ : Equiv.Perm (Fin B.length)) :
    HEq (refinedPermutation (permutedShape B σ) (permutedRefinement B S σ) ρ)
      (refinedPermutation B S (ρ * σ) * (refinedPermutation B S σ)⁻¹) := by
  apply heq_perm_of_val (permutedFlatten_length B S σ)
  intro x
  obtain ⟨q, rfl⟩ :=
    ((permutedShape B σ).flattenBlockEquiv (permutedRefinement B S σ)).surjective x
  let e := Equiv.sigmaCongrLeft
    (β := fun j : Fin B.length => Fin (permutedRefinement B S σ j).length) ρ.symm
  obtain ⟨⟨i, a⟩, rfl⟩ := e.surjective q
  have hq : Fin.cast (permutedFlatten_length B S σ)
      ((permutedShape B σ).flattenBlockEquiv (permutedRefinement B S σ) ⟨ρ⁻¹ i, a⟩) =
      refinedPermutation B S σ (B.flattenBlockEquiv S ⟨σ⁻¹ (ρ⁻¹ i), a⟩) :=
    Fin.ext (refinedPermutation_apply_val B S σ (ρ⁻¹ i) a).symm
  change ((refinedPermutation B S (ρ * σ) * (refinedPermutation B S σ)⁻¹)
      (Fin.cast (permutedFlatten_length B S σ)
        ((permutedShape B σ).flattenBlockEquiv (permutedRefinement B S σ) ⟨ρ⁻¹ i, a⟩))).val =
    (refinedPermutation (permutedShape B σ) (permutedRefinement B S σ) ρ
      ((permutedShape B σ).flattenBlockEquiv (permutedRefinement B S σ) ⟨ρ⁻¹ i, a⟩)).val
  rw [hq, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  exact (refinedPermutation_apply_val B S (ρ * σ) i a).trans
    (refinedPermutation_apply_val (permutedShape B σ) (permutedRefinement B S σ) ρ i a).symm

end Langlands.NormalizedIntertwining
