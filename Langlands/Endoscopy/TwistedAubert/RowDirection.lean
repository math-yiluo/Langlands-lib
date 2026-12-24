import Langlands.Endoscopy.TwistedAubert.NormalizedLine
import Langlands.Endoscopy.TwistedAubert.CellPartners
import Langlands.Representation.CuspidalSupport.BlockPermutation
import Langlands.Representation.Geometric.RefinementSolomonCoefficients

/-! # The permutation and the direction of specialization of a whole cell -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert
open GeneralLinear Geometric CuspidalSupport NormalizedIntertwining
variable {n r : ℕ} {B C : BlockShape n} {σ : Equiv.Perm (Fin B.length)}

namespace RowAssignment
variable (x : RowAssignment B C)

/-- The new position of a column after stable sorting by target row. -/
def order : Equiv.Perm (Fin B.length) := (Tuple.sort x.val).symm

theorem sorted : Monotone (x.val ∘ x.order.symm) := Tuple.monotone_sort _

theorem ties {i j : Fin B.length} (h : i < j)
    (he : x.val (x.order.symm i) = x.val (x.order.symm j)) :
    x.order.symm i < x.order.symm j :=
  (Tuple.eq_sort_iff.mp (show x.order.symm = Tuple.sort x.val from rfl)).2 i j h he

theorem inverted {ij : Fin B.length × Fin B.length}
    (h : ij ∈ permutationInversions B.length x.order) : x.val ij.2 < x.val ij.1 := by
  obtain ⟨hi,hj⟩ := (mem_permutationInversions_iff _ _ _).mp h
  have hle := x.sorted hj.le
  simp only [Function.comp_apply,Equiv.symm_apply_apply] at hle
  apply lt_of_le_of_ne hle
  intro he
  have hh := x.ties hj (by simpa only [Equiv.symm_apply_apply] using he)
  simp only [Equiv.symm_apply_apply] at hh
  exact hi.not_ge hh.le

theorem cell_sort : x.cell.val.val.symm = Tuple.sort (x.val ∘ blockIndex B) := by
  have he : (x.val ∘ blockIndex B) ∘ x.cell.val.val.symm = blockIndex C := by
    funext i
    simp only [Function.comp_apply,← x.cell_label,Equiv.apply_symm_apply]
  apply Tuple.eq_sort_iff.mpr
  refine ⟨he.symm ▸ blockIndex_monotone C,?_⟩
  intro i j hij ht
  apply (strictMono_index_iff C _).mp x.cell.val.property.2 i j _ hij
  rw [← he]
  exact ht

theorem block_sort : (B.blockPermutation x.order.symm).symm =
    Tuple.sort (x.val ∘ blockIndex B) := by
  let A := B.permute x.order.symm
  let w := B.blockPermutation x.order.symm
  have he (i : Fin n) : blockIndex B (w.symm i) = x.order.symm (blockIndex A i) := by
    obtain ⟨i,rfl⟩ := w.surjective i
    rw [w.symm_apply_apply]
    exact (x.order.symm.apply_symm_apply (blockIndex B i)).symm.trans
      (congrArg x.order.symm (blockIndex_blockPermutation B x.order.symm i)).symm
  apply Tuple.eq_sort_iff.mpr
  constructor
  · intro i j hij
    change x.val (blockIndex B (w.symm i)) ≤ x.val (blockIndex B (w.symm j))
    rw [he,he]
    exact x.sorted (blockIndex_monotone A hij)
  · intro i j hij ht
    change x.val (blockIndex B (w.symm i)) = x.val (blockIndex B (w.symm j)) at ht
    rw [he,he] at ht
    rcases (blockIndex_monotone A hij.le).eq_or_lt with heq | hlt
    · exact (strictMono_index_iff A _).mp
        (isMinimalRepresentative_blockPermutation B x.order.symm).2 i j heq hij
    · have hl : blockIndex B (w.symm i) < blockIndex B (w.symm j) := by
        rw [he,he]
        exact x.ties hlt ht
      exact lt_of_not_ge fun h => hl.not_ge (blockIndex_monotone B h)

theorem cell_permutation : x.cell.val.val = B.blockPermutation x.order⁻¹ := by
  exact Equiv.symm_bijective.injective (x.cell_sort.trans x.block_sort.symm)

theorem fine_label (i : Fin n) :
    blockIndex (permutedShape B x.order) (x.cell.val.val i) = x.order (blockIndex B i) := by
  rw [x.cell_permutation]
  exact blockIndex_blockPermutation B x.order.symm i

theorem row_label (i : Fin n) : blockIndex C i =
    x.val (x.order.symm (blockIndex (permutedShape B x.order) i)) := by
  obtain ⟨i,rfl⟩ := x.cell.val.val.surjective i
  rw [x.cell_label,x.fine_label,x.order.symm_apply_apply]

theorem source_shape {K : Type*} [Field K] (S : BlockRefinement B)
    (hS : sourceLevi K B C x.cell.val.val = refinedLevi K B S) :
    B.flatten S = B :=
  blockWeyl_injective ((blockWeyl_flatten_eq_intersection K B C _ S hS).trans x.cell.property)

theorem target_shape {K : Type*} [Field K] (R : BlockRefinement C)
    (hR : sourceLevi K C B x.cell.val.val⁻¹ = refinedLevi K C R) :
    C.flatten R = permutedShape B x.order := by
  apply blockWeyl_injective
  rw [blockWeyl_flatten_eq_intersection K C B _ R hR]
  have label (i : Fin n) : blockIndex (permutedShape B x.order) i =
      x.order (blockIndex B (x.cell.val.val⁻¹ i)) := by
    obtain ⟨i,rfl⟩ := x.cell.val.val.surjective i
    rw [x.fine_label,Equiv.Perm.inv_def,Equiv.symm_apply_apply]
  ext v
  change (v ∈ blockWeyl C ∧
    x.cell.val.val⁻¹ * v * (x.cell.val.val⁻¹)⁻¹ ∈ blockWeyl B) ↔
    ∀ i, blockIndex (permutedShape B x.order) (v i) =
      blockIndex (permutedShape B x.order) i
  constructor
  · rintro ⟨_,h⟩ i
    rw [label,label]
    apply congrArg x.order
    have he := h (x.cell.val.val⁻¹ i)
    simpa only [Equiv.Perm.mul_apply,Equiv.Perm.inv_def,Equiv.symm_symm,
      Equiv.apply_symm_apply] using he
  · intro h
    constructor
    · intro i
      rw [x.row_label,x.row_label,h]
    · intro i
      have he := h (x.cell.val.val i)
      rw [label,x.fine_label] at he
      simpa only [Equiv.Perm.mul_apply,inv_inv] using x.order.injective he

/-- The centered target-row index, pulled back to the original columns. -/
def direction (i : Fin B.length) : ℂ :=
  ((x.val i).val : ℂ) - ((x.val i).rev.val : ℂ)

theorem direction_reflect (h : ∀ i, x.val (σ i) = (x.val i).rev) (i : Fin B.length) :
    x.direction (σ i) = -x.direction i := by
  simp only [direction,h,Fin.rev_rev,neg_sub]

theorem direction_fixed (h : ∀ i, x.val (σ i) = (x.val i).rev) {i} (hi : σ i = i) :
    x.direction i = 0 := by
  have he := h i
  rw [hi] at he
  rw [direction,← he,sub_self]

theorem separates : CompactVariation.Separates x.order x.direction := by
  intro ij hij
  have h := x.inverted hij
  have h₁ : ((x.val ij.2).val : ℝ) + 1 ≤ ((x.val ij.1).val : ℝ) := by
    exact_mod_cast (show (x.val ij.2).val + 1 ≤ (x.val ij.1).val from h)
  have h₂ : ((x.val ij.1).rev.val : ℝ) ≤ ((x.val ij.2).rev.val : ℝ) := by
    exact_mod_cast (show (x.val ij.1).rev.val ≤ (x.val ij.2).rev.val from Fin.rev_le_rev.mpr h.le)
  simp only [direction,Complex.sub_re,Complex.natCast_re]
  linarith

end RowAssignment

namespace ColumnOrbits
variable {P : PairSizes n r} (L : ColumnOrbits B σ P)

/-- Recover the actual row assignment and its reflection rule from a fixed whole cell. -/
theorem assignment_of_fixed (hc : C.reverse = C) (w : WholeCell B C)
    (hw : weylDoubleCoset B C w.val = DoubleCoset.mk (blockWeyl C) (blockWeyl B)
      (Fin.revPerm * w.val.val * L.coordinates⁻¹)) :
    ∃ x : RowAssignment B C, x.cell = w ∧ ∀ i, x.val (σ i) = (x.val i).rev := by
  obtain ⟨x,rfl⟩ := RowAssignment.cell_bijective.surjective w
  refine ⟨x,rfl,?_⟩
  exact (x.transport_iff x L.coordinates Fin.revPerm σ Fin.revPerm L.coordinates_block
    (RowOrbits.block_rev hc)).mp hw

end ColumnOrbits
end Langlands.Endoscopy.TwistedAubert
