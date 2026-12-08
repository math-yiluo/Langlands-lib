import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentStageFamily
import Langlands.Representation.NormalizedIntertwining.SegmentReversalMatrices
import Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics

/-!
# The reversal inside segments is block diagonal

The Weyl representative and the inversion radical of the archimedean intertwining integral for
the reversal inside the segments are block diagonal along the segment block shape, with the
blocks of the reversals of the segments. See the paired Markdown.
-/

open scoped Manifold ContDiff Matrix.Norms.Operator Topology NNReal

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.Stages

open Langlands.GeneralLinear Langlands.Archimedean
open Langlands.Geometric (blockPermOf blockPermOf_index index_strictMono)

variable {F : Type} [RCLike F] {m : ℕ} (n k : Fin m → ℕ)

local notation "B₀" => segmentShape n k
local notation "C₀" => segmentBlockShape n k
local notation "S₀" => segmentRefinement n k
local notation "w" => segmentReversal k

/-! ### The coordinate permutation -/

theorem index_eq_of_shape_eq' {N : ℕ} {B D : BlockShape N} (h : B = D)
    {i : Fin B.length} {j : Fin D.length} {a : Fin (B.size i)} {b : Fin (D.size j)}
    (hij : i.val = j.val) (hab : a.val = b.val) : B.index i a = D.index j b := by
  subst D
  obtain rfl : i = j := Fin.ext hij
  obtain rfl : a = b := Fin.ext hab
  rfl

theorem permutedShape_segmentRefinement' (i : Fin m) :
    permutedShape (S₀ i) Fin.revPerm = S₀ i :=
  BlockShape.ext_of_size rfl fun _ => rfl

theorem segmentStagePermutedIndex' (i : Fin m) (j : Fin (k i + 1)) (x : Fin (n i + 1)) :
    (C₀).index i ((permutedShape (S₀ i) Fin.revPerm).index j x) =
      (permutedShape B₀ w).index (segmentPosition k ⟨i, j⟩)
        (Fin.cast (segmentReversedBlockSize n k i j).symm x) := by
  have h : (permutedShape (S₀ i) Fin.revPerm).index j x = (S₀ i).index j x :=
    index_eq_of_shape_eq' (permutedShape_segmentRefinement' n k i) rfl rfl
  rw [h, segmentStageIndex n k i j x]
  exact index_eq_of_shape_eq' (permutedShape_segmentReversal n k).symm rfl rfl

local notation "τ" => BlockShape.blockPermutation B₀ w⁻¹
local notation "τᵢ" i => BlockShape.blockPermutation (S₀ i)
  (Fin.revPerm : Equiv.Perm (Fin (k i + 1)))⁻¹

theorem segmentBlockPermutation_symm_index' (i : Fin m) (x : Fin ((C₀).size i)) :
    (τ).symm ((C₀).index i x) = (C₀).index i ((τᵢ i).symm x) := by
  obtain ⟨⟨j, a⟩, rfl⟩ := (permutedShape (S₀ i) Fin.revPerm).indexEquiv.surjective x
  change (τ).symm ((C₀).index i ((permutedShape (S₀ i) Fin.revPerm).index j a)) =
    (C₀).index i ((τᵢ i).symm ((permutedShape (S₀ i) Fin.revPerm).index j a))
  refine (congrArg ((τ).symm : _ → _) (segmentStagePermutedIndex' n k i j a)).trans ?_
  refine (Unnormalized.blockPermutation_inv_index B₀ w _ _).trans ?_
  refine Eq.trans ?_ (congrArg ((C₀).index i : _ → _)
    (Unnormalized.blockPermutation_inv_index (S₀ i) Fin.revPerm j a).symm)
  refine Eq.trans ?_ (segmentStageIndex n k i j.rev a).symm
  refine index_eq_of_shape_eq' (B := B₀) (D := B₀) rfl ?_ ?_
  · change ((w⁻¹ (segmentPosition k ⟨i, j⟩)).val) = (segmentPosition k ⟨i, j.rev⟩).val
    rw [show w⁻¹ = w from segmentReversal_symm k, segmentReversal_position k i j]
  · rfl

theorem segmentBlockPermutation_index' (i : Fin m) (x : Fin ((C₀).size i)) :
    τ ((C₀).index i x) = (C₀).index i ((τᵢ i) x) := by
  apply (τ).symm.injective
  rw [Equiv.symm_apply_apply, segmentBlockPermutation_symm_index' n k i ((τᵢ i) x),
    Equiv.symm_apply_apply]

theorem segmentBlockPermutation_eq' :
    τ = blockPermOf C₀ (fun i => τᵢ i) := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨i, a⟩, rfl⟩ := (C₀).indexEquiv.surjective x
  change τ ((C₀).index i a) = blockPermOf C₀ (fun j => τᵢ j) ((C₀).index i a)
  exact (segmentBlockPermutation_index' n k i a).trans
    (blockPermOf_index C₀ (fun j => τᵢ j) i a).symm

/-! ### Tits lifts of block permutations -/

section TitsLift

variable {N : ℕ} (D : BlockShape N) (v : ∀ i, Equiv.Perm (Fin (D.size i)))

theorem titsExponent_blockPermOf' (i : Fin D.length) (a : Fin (D.size i)) :
    titsExponent (blockPermOf D v) (D.index i a) = titsExponent (v i) a := by
  classical
  unfold titsExponent
  symm
  refine Finset.card_bij (fun b _ => D.index i b) ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rw [blockPermOf_index, blockPermOf_index]
    exact ⟨index_strictMono D i hb.1, index_strictMono D i hb.2⟩
  · exact fun _ _ _ _ h => (D.index i).injective h
  · intro x hx
    obtain ⟨⟨j, b⟩, rfl⟩ := D.indexEquiv.surjective x
    change D.index j b ∈ _ at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, blockPermOf_index] at hx
    have hij := Unnormalized.le_of_index_lt D a b hx.1
    have hji := Unnormalized.le_of_index_lt D (v j b) (v i a) hx.2
    have heq : j = i := le_antisymm hji hij
    subst j
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (index_strictMono D i).lt_iff_lt.mp hx.1,
      (index_strictMono D i).lt_iff_lt.mp hx.2⟩, rfl⟩

theorem titsLift_entry' (η : Equiv.Perm (Fin N)) (x y : Fin N) :
    titsLift F η x y = if η y = x then (-1 : F) ^ titsExponent η y else 0 := by
  change (((permutation N F η).val : Matrix _ _ F) *
    Matrix.diagonal (fun j => (-1 : F) ^ titsExponent η j)) x y = _
  rw [Matrix.mul_diagonal]
  change permutation N F η x y * _ = _
  rw [permutation_entry]
  split <;> simp

theorem titsLift_blockPermOf' :
    titsLift F (blockPermOf D v) = D.leviEmbedding F (fun i => titsLift F (v i)) := by
  apply Matrix.GeneralLinearGroup.ext
  intro x y
  obtain ⟨⟨i, a⟩, rfl⟩ := D.indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := D.indexEquiv.surjective y
  change titsLift F (blockPermOf D v) (D.index i a) (D.index j b) =
    D.leviEmbedding F (fun l => titsLift F (v l)) (D.index i a) (D.index j b)
  rw [titsLift_entry', blockPermOf_index]
  by_cases hij : i = j
  · subst j
    rw [D.leviEmbedding_apply_same, titsLift_entry', titsExponent_blockPermOf']
    simp only [(D.index i).injective.eq_iff]
  · rw [D.leviEmbedding_apply_ne F _ a b hij]
    refine ite_eq_right fun h => hij ?_
    exact (congrArg Sigma.fst (D.indexEquiv.injective h) : j = i).symm

end TitsLift

/-- **The Weyl representative of the reversal inside segments** is the block diagonal of the
Weyl representatives of the reversals of the segments. -/
theorem weylRepresentative_segmentReversal' :
    weylRepresentative F B₀ w =
      (C₀).leviEmbedding F (fun i => weylRepresentative F (S₀ i) Fin.revPerm) := by
  change titsLift F τ = _
  exact (congrArg (titsLift F) (segmentBlockPermutation_eq' n k)).trans
    (titsLift_blockPermOf' C₀ _)

/-! ### Inversion radicals -/

section Radicals

variable {n k}

theorem inversionRadical_entry' {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))
    (x : InversionCoordinates B σ → F) (a b : Fin N) :
    inversionRadical F B σ x a b =
      if h : IsInversionRoot (B.blockPermutation σ⁻¹) (a, b) then
        x ((Unnormalized.inversionCoordinatesEquiv B σ).symm ⟨(a, b), h⟩)
      else if a = b then 1 else 0 := by
  let e := Unnormalized.inversionCoordinatesEquiv B σ
  let X := x ∘ e.symm
  have hx : (fun c => X (e c)) = x := by
    funext c
    simp [X]
  calc
    _ = inversionRadical F B σ (fun c => X (e c)) a b :=
      congrArg (fun y => inversionRadical F B σ y a b) hx.symm
    _ = ((inversionCoordinates (B.blockPermutation σ⁻¹)).symm X).val a b :=
      congrArg (fun g : Langlands.GeneralLinear N F => g a b)
        (inversionRadical_eq_inversionCoordinates_symm B σ F X)
    _ = _ := inversionCoordinates_symm_entry _ X a b

variable (n k) in
theorem segmentInversionRoot_coordinates' (i : Fin m)
    (q : InversionCoordinates (S₀ i) Fin.revPerm) :
    let r := (Unnormalized.inversionCoordinatesEquiv (S₀ i) Fin.revPerm q).val
    (Unnormalized.inversionCoordinatesEquiv B₀ w
      (segmentInversionCoordinatesEquiv n k ⟨i, q⟩)).val =
      ((C₀).index i r.1, (C₀).index i r.2) := by
  rcases q with ⟨⟨⟨⟨a, b⟩, hab⟩, hrev⟩, ⟨u, v⟩⟩
  exact Prod.ext (segmentStagePermutedIndex' n k i a u).symm
    (segmentStagePermutedIndex' n k i b v).symm

variable (n k) in
theorem segmentInversionRoot_iff' (i : Fin m) (a b : Fin ((C₀).size i)) :
    IsInversionRoot τ ((C₀).index i a, (C₀).index i b) ↔ IsInversionRoot (τᵢ i) (a, b) := by
  change ((C₀).index i a < (C₀).index i b ∧
      (τ).symm ((C₀).index i b) < (τ).symm ((C₀).index i a)) ↔
    a < b ∧ (τᵢ i).symm b < (τᵢ i).symm a
  rw [segmentBlockPermutation_symm_index' n k i a, segmentBlockPermutation_symm_index' n k i b]
  exact and_congr (index_strictMono C₀ i).lt_iff_lt (index_strictMono C₀ i).lt_iff_lt

variable (n k) in
/-- **The inversion radical of the reversal inside segments** is the block diagonal of the
inversion radicals of the reversals of the segments. -/
theorem inversionRadical_segmentReversal' (x : InversionCoordinates B₀ w → F) :
    inversionRadical F B₀ w x = (C₀).leviEmbedding F
      (fun i => inversionRadical F (S₀ i) Fin.revPerm
        (fun q => x (segmentInversionCoordinatesEquiv n k ⟨i, q⟩))) := by
  let g : (C₀).Levi F := fun i =>
    inversionRadical F (S₀ i) Fin.revPerm (fun q => x (segmentInversionCoordinatesEquiv n k ⟨i, q⟩))
  apply Matrix.GeneralLinearGroup.ext
  intro y z
  obtain ⟨⟨i, a⟩, rfl⟩ := (C₀).indexEquiv.surjective y
  obtain ⟨⟨j, b⟩, rfl⟩ := (C₀).indexEquiv.surjective z
  change inversionRadical F B₀ w x ((C₀).index i a) ((C₀).index j b) =
    (C₀).leviEmbedding F g ((C₀).index i a) ((C₀).index j b)
  rw [inversionRadical_entry' B₀ w x]
  by_cases hij : i = j
  · subst j
    rw [BlockShape.leviEmbedding_apply_same]
    change _ = inversionRadical F (S₀ i) Fin.revPerm _ a b
    rw [inversionRadical_entry' (S₀ i) Fin.revPerm]
    have hr := segmentInversionRoot_iff' n k i a b
    by_cases h : IsInversionRoot (τᵢ i) (a, b)
    · refine (dite_eq_left (hr.mpr h)).trans (Eq.trans ?_ (dite_eq_left h).symm)
      apply congrArg x
      apply (Unnormalized.inversionCoordinatesEquiv B₀ w).injective
      apply Subtype.ext
      let e := Unnormalized.inversionCoordinatesEquiv (S₀ i) Fin.revPerm
      let q := e.symm ⟨(a, b), h⟩
      refine Eq.trans ?_ (segmentInversionRoot_coordinates' n k i q).symm
      rw [Equiv.apply_symm_apply]
      have hq : e q = ⟨(a, b), h⟩ := Equiv.apply_symm_apply e _
      exact congrArg (fun r : InversionRoot (τᵢ i) =>
        ((C₀).index i r.val.1, (C₀).index i r.val.2)) hq.symm
    · refine (dite_eq_right (h ∘ hr.mp)).trans (Eq.trans ?_ (dite_eq_right h).symm)
      simp only [((C₀).index i).injective.eq_iff]
  · rw [BlockShape.leviEmbedding_apply_ne _ F g a b hij]
    have hne : (C₀).index i a ≠ (C₀).index j b :=
      fun h => hij (congrArg Sigma.fst ((C₀).indexEquiv.injective h))
    have hn : ¬IsInversionRoot τ ((C₀).index i a, (C₀).index j b) := by
      intro h
      change (C₀).index i a < (C₀).index j b ∧
        (τ).symm ((C₀).index j b) < (τ).symm ((C₀).index i a) at h
      rw [segmentBlockPermutation_symm_index' n k j b,
        segmentBlockPermutation_symm_index' n k i a] at h
      exact hij (le_antisymm (Unnormalized.le_of_index_lt C₀ a b h.1)
        (Unnormalized.le_of_index_lt C₀ ((τᵢ j).symm b) ((τᵢ i).symm a) h.2))
    exact (dite_eq_right hn).trans (ite_eq_right hne)

end Radicals

end Langlands.NormalizedIntertwining.Archimedean.Stages
