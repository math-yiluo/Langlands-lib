import Langlands.Representation.NormalizedIntertwining.Archimedean.LabelledInducingData
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagram
import Langlands.Representation.NormalizedIntertwining.SegmentReversalGeometry

/-! # Reindexing whole segments on the fine list -/

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {m : ℕ} (k : Fin m → ℕ) (τ : Equiv.Perm (Fin m))

/-- The fine length is preserved by reindexing whole segments. -/
theorem segmentReindexLength : ∑ i, ((k ∘ τ) i + 1) = ∑ i, (k i + 1) :=
  Fintype.sum_equiv τ _ _ (fun _ => rfl)

/-- The fine permutation from the original segment order to the order indexed by `τ`. -/
def segmentReindexPermutation : Equiv.Perm (Fin (∑ i, (k i + 1))) :=
  (((finCongr (segmentReindexLength k τ).symm).trans (segmentPosition (k ∘ τ)).symm).trans
    ((Equiv.sigmaCongr τ (fun i => Equiv.refl (Fin (k (τ i) + 1)))).trans
      (segmentPosition k))).symm

theorem segmentReindexPermutation_inv_position (i : Fin m) (j : Fin (k (τ i) + 1)) :
    (segmentReindexPermutation k τ)⁻¹
      (Fin.cast (segmentReindexLength k τ) (segmentPosition (k ∘ τ) ⟨i, j⟩)) =
      segmentPosition k ⟨τ i, j⟩ := by
  change segmentPosition k (Equiv.sigmaCongr τ (fun i => Equiv.refl (Fin (k (τ i) + 1)))
    ((segmentPosition (k ∘ τ)).symm
      ((finCongr (segmentReindexLength k τ)).symm
        ((finCongr (segmentReindexLength k τ)) (segmentPosition (k ∘ τ) ⟨i, j⟩))))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

theorem segmentReindexPermutation_position (i : Fin m) (j : Fin (k (τ i) + 1)) :
    segmentReindexPermutation k τ (segmentPosition k ⟨τ i, j⟩) =
      Fin.cast (segmentReindexLength k τ) (segmentPosition (k ∘ τ) ⟨i, j⟩) := by
  rw [← segmentReindexPermutation_inv_position k τ i j]
  exact Equiv.apply_symm_apply _ _

/-- Reindexing whole segments conjugates the product of the within-segment reversals. -/
theorem segmentReindexPermutation_reversal :
    HEq (segmentReversal (k ∘ τ))
      (segmentReindexPermutation k τ * segmentReversal k * (segmentReindexPermutation k τ)⁻¹) := by
  apply finPermutation_heq_of_val (segmentReindexLength k τ)
  intro j
  obtain ⟨⟨i, l⟩, rfl⟩ := (segmentPosition (k ∘ τ)).surjective j
  rw [segmentReversal_position, Equiv.Perm.mul_apply, segmentReindexPermutation_inv_position,
    Equiv.Perm.mul_apply, segmentReversal_position, segmentReindexPermutation_position]
  rfl

variable {F : Type} [RCLike F] (n : Fin m → ℕ)

/-- Reindexing whole segments by their fine positions preserves the block sizes,
representations, and exponents at the corresponding positions. -/
theorem segmentReindexPermutation_inducingData (δ : ∀ i, Block F (n i + 1)) (x : Fin m → ℂ) :
    let c := segmentReindexPermutation k τ
    HEq (permutedShape (segmentShape n k) c) (segmentShape (n ∘ τ) (k ∘ τ)) ∧
    HEq (permutedBlocks c (segmentBlocks k δ))
      (segmentBlocks (n := n ∘ τ) (k ∘ τ) (fun i => δ (τ i))) ∧
    HEq (permutedParameter (B := segmentShape n k) c (segmentParameter k x))
      (segmentParameter (k ∘ τ) (x ∘ τ)) := by
  intro c
  let e := (segmentPosition (k ∘ τ)).trans (finCongr (segmentReindexLength k τ))
  let e' := segmentPosition (k ∘ τ)
  have he (i : Fin m) (j : Fin (k (τ i) + 1)) : c⁻¹ (e ⟨i, j⟩) = segmentPosition k ⟨τ i, j⟩ :=
    segmentReindexPermutation_inv_position k τ i j
  have hdata := inducingData_heq_of_labels (F := F)
    (π := permutedBlocks c (segmentBlocks k δ))
    (π' := segmentBlocks (n := n ∘ τ) (k ∘ τ) (fun i => δ (τ i)))
    (s := permutedParameter (B := segmentShape n k) c (segmentParameter k x))
    (s' := segmentParameter (k ∘ τ) (x ∘ τ)) e e' (fun _ => rfl) ?_ ?_ ?_
  · exact hdata.2
  · rintro ⟨i, j⟩
    change n ((segmentPosition k).symm (c⁻¹ (e ⟨i, j⟩))).1 + 1 =
      n (τ ((segmentPosition (k ∘ τ)).symm (e' ⟨i, j⟩)).1) + 1
    rw [he, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rintro ⟨i, j⟩
    change HEq (δ ((segmentPosition k).symm (c⁻¹ (e ⟨i, j⟩))).1)
      (δ (τ ((segmentPosition (k ∘ τ)).symm (e' ⟨i, j⟩)).1))
    rw [he, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rintro ⟨i, j⟩
    change segmentParameter k x (c⁻¹ (e ⟨i, j⟩)) = segmentParameter (k ∘ τ) (x ∘ τ) (e' ⟨i, j⟩)
    rw [he]
    unfold segmentParameter
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    rfl

/-- The induced permutation on fine positions preserves local reversals under reindexing. -/
def DiscreteSeriesSegmentReindexingStatement : Prop :=
  ∀ (m : ℕ) (k : Fin m → ℕ) (τ : Equiv.Perm (Fin m)),
    HEq (segmentReversal (k ∘ τ))
      (segmentReindexPermutation k τ * segmentReversal k * (segmentReindexPermutation k τ)⁻¹)

theorem discreteSeriesSegmentReindexing : DiscreteSeriesSegmentReindexingStatement :=
  fun _ k τ => segmentReindexPermutation_reversal k τ

end Langlands.NormalizedIntertwining.Archimedean
