import Langlands.Representation.NormalizedIntertwining.BlockDiagonalGeometry
import Langlands.Representation.NormalizedIntertwining.SegmentReversalMatrices

/-!
# Matrices for block-diagonal permutations

The coordinate permutation of a block-diagonal permutation preserves every outer block and
acts there by the inner permutation. Its Weyl representative, its inversion radical and the
conjugated radical point are block diagonal.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis

variable {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (σ : ∀ g, Equiv.Perm (Fin (S g).length))

local notation "e" => B.flattenBlockEquiv S
local notation "w" => blockDiagonalPermutation B S σ

private theorem index_eq_of_shape_eq' {B D : BlockShape N} (h : B = D)
    {i : Fin B.length} {j : Fin D.length} {a : Fin (B.size i)} {b : Fin (D.size j)}
    (hij : i.val = j.val) (hab : a.val = b.val) : B.index i a = D.index j b := by
  subst D
  obtain rfl : i = j := Fin.ext hij
  obtain rfl : a = b := Fin.ext hab
  rfl

private theorem blockDiagonalStagePermutedIndex (i : Fin B.length) (j : Fin (S i).length)
    (x : Fin ((permutedShape (S i) (σ i)).size j)) :
    B.index i ((permutedShape (S i) (σ i)).index j x) =
      (permutedShape (B.flatten S) w).index (e ⟨i, j⟩)
        (Fin.cast (blockDiagonalPermutedSize B S σ i j).symm x) := by
  have h := B.index_index_eq_flatten (blockDiagonalRefinement B S σ) ⟨i, j⟩ x
  refine h.trans (index_eq_of_shape_eq' (permutedShape_flatten_blockDiagonal B S σ).symm rfl rfl)

local notation "τ" => BlockShape.blockPermutation (B.flatten S) w⁻¹
local notation "τᵢ" i => BlockShape.blockPermutation (S i) (σ i)⁻¹

private theorem blockDiagonalBlockPermutation_symm_index (i : Fin B.length) (x : Fin (B.size i)) :
    (τ).symm (B.index i x) = B.index i ((τᵢ i).symm x) := by
  obtain ⟨⟨j, a⟩, rfl⟩ := (permutedShape (S i) (σ i)).indexEquiv.surjective x
  change (τ).symm (B.index i ((permutedShape (S i) (σ i)).index j a)) =
    B.index i ((τᵢ i).symm ((permutedShape (S i) (σ i)).index j a))
  refine (congrArg ((τ).symm : _ → _) (blockDiagonalStagePermutedIndex B S σ i j a)).trans ?_
  refine (Unnormalized.blockPermutation_inv_index (B.flatten S) w _ _).trans ?_
  refine Eq.trans ?_ (congrArg (B.index i : _ → _)
    (Unnormalized.blockPermutation_inv_index (S i) (σ i) j a).symm)
  refine Eq.trans ?_ (B.index_index_eq_flatten S ⟨i, (σ i)⁻¹ j⟩ _).symm
  refine index_eq_of_shape_eq' (B := B.flatten S) (D := B.flatten S) rfl ?_ ?_
  · rw [blockDiagonalPermutation_symm_apply]
  · rfl

private theorem blockDiagonalBlockPermutation_index (i : Fin B.length) (x : Fin (B.size i)) :
    τ (B.index i x) = B.index i ((τᵢ i) x) := by
  apply (τ).symm.injective
  rw [Equiv.symm_apply_apply, blockDiagonalBlockPermutation_symm_index B S σ i ((τᵢ i) x),
    Equiv.symm_apply_apply]

private theorem blockDiagonalBlockPermutation_eq :
    τ = blockPermOf B (fun i => τᵢ i) := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
  change τ (B.index i a) = blockPermOf B (fun j => τᵢ j) (B.index i a)
  exact (blockDiagonalBlockPermutation_index B S σ i a).trans
    (blockPermOf_index B (fun j => τᵢ j) i a).symm

section TitsLift

variable {p : ℕ} [Fact p.Prime] {F : PadicField p}
  (D : BlockShape N) (v : ∀ i, Equiv.Perm (Fin (D.size i)))

private theorem titsExponent_blockPermOf' (i : Fin D.length) (a : Fin (D.size i)) :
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

private theorem titsLift_entry' (η : Equiv.Perm (Fin N)) (x y : Fin N) :
    titsLift F η x y = if η y = x then (-1 : F.Carrier) ^ titsExponent η y else 0 := by
  change (((permutation N F.Carrier η).val : Matrix _ _ F.Carrier) *
    Matrix.diagonal (fun j => (-1 : F.Carrier) ^ titsExponent η j)) x y = _
  rw [Matrix.mul_diagonal]
  change permutation N F.Carrier η x y * _ = _
  rw [permutation_entry]
  split <;> simp

private theorem titsLift_blockPermOf' :
    titsLift F (blockPermOf D v) = D.leviEmbedding F.Carrier (fun i => titsLift F (v i)) := by
  apply Matrix.GeneralLinearGroup.ext
  intro x y
  obtain ⟨⟨i, a⟩, rfl⟩ := D.indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := D.indexEquiv.surjective y
  change titsLift F (blockPermOf D v) (D.index i a) (D.index j b) =
    D.leviEmbedding F.Carrier (fun l => titsLift F (v l)) (D.index i a) (D.index j b)
  rw [titsLift_entry', blockPermOf_index]
  by_cases hij : i = j
  · subst j
    rw [D.leviEmbedding_apply_same, titsLift_entry', titsExponent_blockPermOf']
    simp only [(D.index i).injective.eq_iff]
  · rw [D.leviEmbedding_apply_ne F.Carrier _ a b hij]
    refine ite_eq_right fun h => hij ?_
    exact (congrArg Sigma.fst (D.indexEquiv.injective h) : j = i).symm

end TitsLift

/-- The Tits lift of a block-diagonal permutation is the block diagonal of the Tits lifts of
the inner permutations, with their original signs. -/
theorem weylRepresentative_blockDiagonal {p : ℕ} [Fact p.Prime] (F : PadicField p) :
    weylRepresentative (F := F) (B.flatten S) w =
      B.leviEmbedding F.Carrier (fun i => weylRepresentative (F := F) (S i) (σ i)) := by
  change titsLift F τ = _
  exact (congrArg (titsLift F) (blockDiagonalBlockPermutation_eq B S σ)).trans
    (titsLift_blockPermOf' B _)

section Radicals

variable {p : ℕ} [Fact p.Prime] {F : PadicField p}

private theorem inversionRadical_entry' (D : BlockShape N) (η : Equiv.Perm (Fin D.length))
    (x : InversionCoordinates D η → F.Carrier) (a b : Fin N) :
    inversionRadical D η x a b =
      if h : IsInversionRoot (D.blockPermutation η⁻¹) (a, b) then
        x ((Unnormalized.inversionCoordinatesEquiv D η).symm ⟨(a, b), h⟩)
      else if a = b then 1 else 0 := by
  let := F.canonicalTopologicalData.topology
  let := isTopologicalRing F.canonicalTopologicalData
  let c := Unnormalized.inversionCoordinatesEquiv D η
  let X := x ∘ c.symm
  have hx : (fun q => X (c q)) = x := by
    funext q
    simp [X]
  calc
    _ = inversionRadical D η (fun q => X (c q)) a b :=
      congrArg (fun y => inversionRadical D η y a b) hx.symm
    _ = ((inversionCoordinates (D.blockPermutation η⁻¹)).symm X).val a b :=
      congrArg (fun g : GeneralLinear N F.Carrier => g a b)
        (Unnormalized.inversionRadical_eq F D η X)
    _ = _ := inversionCoordinates_symm_entry _ X a b

private theorem blockDiagonalInversionRoot_coordinates (i : Fin B.length)
    (q : InversionCoordinates (S i) (σ i)) :
    let r := (Unnormalized.inversionCoordinatesEquiv (S i) (σ i) q).val
    (Unnormalized.inversionCoordinatesEquiv (B.flatten S) w
      (blockDiagonalInversionCoordinatesEquiv B S σ ⟨i, q⟩)).val =
      (B.index i r.1, B.index i r.2) := by
  rcases q with ⟨⟨⟨⟨a, b⟩, hab⟩, hrev⟩, ⟨u, v⟩⟩
  exact Prod.ext (blockDiagonalStagePermutedIndex B S σ i a u).symm
    (blockDiagonalStagePermutedIndex B S σ i b v).symm

private theorem blockDiagonalInversionRoot_iff (i : Fin B.length) (a b : Fin (B.size i)) :
    IsInversionRoot τ (B.index i a, B.index i b) ↔ IsInversionRoot (τᵢ i) (a, b) := by
  change (B.index i a < B.index i b ∧
      (τ).symm (B.index i b) < (τ).symm (B.index i a)) ↔
    a < b ∧ (τᵢ i).symm b < (τᵢ i).symm a
  rw [blockDiagonalBlockPermutation_symm_index B S σ i a,
    blockDiagonalBlockPermutation_symm_index B S σ i b]
  exact and_congr (index_strictMono B i).lt_iff_lt (index_strictMono B i).lt_iff_lt

/-- In the target coordinates, each outer block contributes the inversion radical of its inner
permutation. -/
theorem inversionRadical_blockDiagonal (x : InversionCoordinates (B.flatten S) w → F.Carrier) :
    inversionRadical (B.flatten S) w x = B.leviEmbedding F.Carrier
      (fun i => inversionRadical (S i) (σ i)
        (fun q => x (blockDiagonalInversionCoordinatesEquiv B S σ ⟨i, q⟩))) := by
  let g : B.Levi F.Carrier := fun i =>
    inversionRadical (S i) (σ i) (fun q => x (blockDiagonalInversionCoordinatesEquiv B S σ ⟨i, q⟩))
  apply Matrix.GeneralLinearGroup.ext
  intro y z
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective y
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective z
  change inversionRadical (B.flatten S) w x (B.index i a) (B.index j b) =
    B.leviEmbedding F.Carrier g (B.index i a) (B.index j b)
  rw [inversionRadical_entry' (B.flatten S) w x]
  by_cases hij : i = j
  · subst j
    rw [BlockShape.leviEmbedding_apply_same]
    change _ = inversionRadical (S i) (σ i) _ a b
    rw [inversionRadical_entry' (S i) (σ i)]
    have hr := blockDiagonalInversionRoot_iff B S σ i a b
    by_cases h : IsInversionRoot (τᵢ i) (a, b)
    · refine (dite_eq_left (hr.mpr h)).trans (Eq.trans ?_ (dite_eq_left h).symm)
      apply congrArg x
      apply (Unnormalized.inversionCoordinatesEquiv (B.flatten S) w).injective
      apply Subtype.ext
      let c := Unnormalized.inversionCoordinatesEquiv (S i) (σ i)
      let q := c.symm ⟨(a, b), h⟩
      refine Eq.trans ?_ (blockDiagonalInversionRoot_coordinates B S σ i q).symm
      rw [Equiv.apply_symm_apply]
      have hq : c q = ⟨(a, b), h⟩ := Equiv.apply_symm_apply c _
      exact congrArg (fun r : InversionRoot (τᵢ i) =>
        (B.index i r.val.1, B.index i r.val.2)) hq.symm
    · refine (dite_eq_right (h ∘ hr.mp)).trans (Eq.trans ?_ (dite_eq_right h).symm)
      simp only [(B.index i).injective.eq_iff]
  · rw [BlockShape.leviEmbedding_apply_ne _ F.Carrier g a b hij]
    have hne : B.index i a ≠ B.index j b :=
      fun h => hij (congrArg Sigma.fst (B.indexEquiv.injective h))
    have hn : ¬IsInversionRoot τ (B.index i a, B.index j b) := by
      intro h
      change B.index i a < B.index j b ∧
        (τ).symm (B.index j b) < (τ).symm (B.index i a) at h
      rw [blockDiagonalBlockPermutation_symm_index B S σ j b,
        blockDiagonalBlockPermutation_symm_index B S σ i a] at h
      exact hij (le_antisymm (Unnormalized.le_of_index_lt B a b h.1)
        (Unnormalized.le_of_index_lt B ((τᵢ j).symm b) ((τᵢ i).symm a) h.2))
    exact (dite_eq_right hn).trans (ite_eq_right hne)

/-- Conjugation to the source keeps the local radical translates in their own outer blocks. -/
theorem forwardRadicalPoint_blockDiagonal (x : InversionCoordinates (B.flatten S) w → F.Carrier) :
    forwardRadicalPoint (B.flatten S) w x = B.leviEmbedding F.Carrier
      (fun i => forwardRadicalPoint (S i) (σ i)
        (fun q => x (blockDiagonalInversionCoordinatesEquiv B S σ ⟨i, q⟩))) := by
  simp only [forwardRadicalPoint, MulAut.conj_apply, weylRepresentative_blockDiagonal B S σ F,
    inversionRadical_blockDiagonal B S σ x, ← map_inv, ← map_mul]
  rfl

end Radicals

end Langlands.NormalizedIntertwining
