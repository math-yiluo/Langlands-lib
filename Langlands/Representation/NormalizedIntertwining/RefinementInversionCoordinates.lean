import Langlands.Representation.NormalizedIntertwining.RefinementWeyl

/-!
# Coordinates of the inversion radical under refinement

The coordinates of an inversion radical can be labelled by inverted pairs of
matrix positions, independently of the block partition used to describe them.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric MeasureTheory

variable {N : ℕ} (B : BlockShape N) (σ : Equiv.Perm (Fin B.length))

private theorem index_lt_index_iff_of_ne (D : BlockShape N) {i j : Fin D.length}
    (hne : i ≠ j) (a : Fin (D.size i)) (b : Fin (D.size j)) :
    D.index i a < D.index j b ↔ i < j := by
  refine ⟨fun h => lt_of_le_of_ne ?_ hne, fun h => D.index_lt_index_of_block_lt h a b⟩
  simpa only [blockIndex_index] using blockIndex_monotone D h.le

private theorem mem_coordinateInversions_iff (i j : Fin B.length)
    (a : Fin ((permutedShape B σ).size i)) (b : Fin ((permutedShape B σ).size j)) :
    ((permutedShape B σ).index i a, (permutedShape B σ).index j b) ∈
        permutationInversions N (B.blockPermutation σ⁻¹).symm ↔
      i < j ∧ σ⁻¹ j < σ⁻¹ i := by
  let D := permutedShape B σ
  rw [mem_permutationInversions_iff]
  change D.index i a < D.index j b ∧
      (B.blockPermutation σ⁻¹).symm (D.index j b) <
        (B.blockPermutation σ⁻¹).symm (D.index i a) ↔ _
  erw [B.blockPermutation_symm_index σ⁻¹ j b, B.blockPermutation_symm_index σ⁻¹ i a]
  by_cases hij : i = j
  · subst j
    constructor
    · rintro ⟨h, h'⟩
      exact (lt_asymm ((index_strictMono D i).lt_iff_lt.mp h)
        ((index_strictMono B (σ⁻¹ i)).lt_iff_lt.mp h')).elim
    · rintro ⟨h, _⟩
      exact (lt_irrefl i h).elim
  · exact (index_lt_index_iff_of_ne D hij a b).and
      (index_lt_index_iff_of_ne B (σ.symm.injective.ne (Ne.symm hij)) b a)

/-- Inversion coordinates are the inverted pairs of matrix positions for the
inverse of the actual Weyl permutation. -/
def inversionPositionEquiv :
    InversionCoordinates B σ ≃ ↥(permutationInversions N (B.blockPermutation σ⁻¹).symm) :=
  let D := permutedShape B σ
  let blocks : InversionCoordinates B σ ≃
      {q : D.Index × D.Index // q.1.1 < q.2.1 ∧ σ⁻¹ q.2.1 < σ⁻¹ q.1.1} :=
    { toFun := fun ⟨ij, a, b⟩ => ⟨(⟨ij.val.val.1, a⟩, ⟨ij.val.val.2, b⟩),
        ij.val.property, ij.property⟩
      invFun := fun ⟨(⟨i, a⟩, ⟨j, b⟩), hij, hji⟩ => ⟨⟨⟨(i, j), hij⟩, hji⟩, a, b⟩
      left_inv := by rintro ⟨⟨⟨⟨i, j⟩, hij⟩, hji⟩, a, b⟩; rfl
      right_inv := by rintro ⟨⟨⟨i, a⟩, ⟨j, b⟩⟩, hij, hji⟩; rfl }
  blocks.trans <| (D.indexEquiv.prodCongr D.indexEquiv).subtypeEquiv
    fun (⟨i, a⟩, ⟨j, b⟩) => (mem_coordinateInversions_iff B σ i j a b).symm

variable {p : ℕ} [Fact p.Prime] {F : PadicField p}

/-- The inversion radical has diagonal entries one and the given coordinates at
the inverted matrix positions. -/
theorem inversionRadical_apply (x : InversionCoordinates B σ → F.Carrier) (r s : Fin N) :
    inversionRadical B σ x r s =
      if r = s then 1 else
        if h : (r, s) ∈ permutationInversions N (B.blockPermutation σ⁻¹).symm then
          x ((inversionPositionEquiv B σ).symm ⟨(r, s), h⟩)
        else 0 := by
  let D := permutedShape B σ
  let X : D.RadicalCoordinates F.Carrier := fun ij a b =>
    if h : σ⁻¹ ij.val.2 < σ⁻¹ ij.val.1 then x ⟨⟨ij, h⟩, (a, b)⟩ else 0
  obtain ⟨⟨i, a⟩, rfl⟩ := D.indexEquiv.surjective r
  obtain ⟨⟨j, b⟩, rfl⟩ := D.indexEquiv.surjective s
  change D.radicalMatrix F.Carrier X (D.index i a) (D.index j b) =
    if D.index i a = D.index j b then 1 else
      if h : (D.index i a, D.index j b) ∈ permutationInversions N (B.blockPermutation σ⁻¹).symm
      then x ((inversionPositionEquiv B σ).symm ⟨(D.index i a, D.index j b), h⟩) else 0
  have hpos := mem_coordinateInversions_iff B σ i j a b
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [D.radicalMatrix_apply_upper _ X hij, ite_eq_right (D.index_lt_index_of_block_lt hij a b).ne]
    by_cases hrev : σ⁻¹ j < σ⁻¹ i
    · have hp := hpos.mpr ⟨hij, hrev⟩
      dsimp only [X]
      rw [dite_eq_left hrev, dite_eq_left hp]
      apply congrArg x
      exact ((inversionPositionEquiv B σ).symm_apply_eq.mpr (Subtype.ext rfl)).symm
    · dsimp only [X]
      rw [dite_eq_right hrev, dite_eq_right (fun hp => hrev (hpos.mp hp).2)]
  · rw [D.radicalMatrix_apply_same]
    by_cases hab : a = b
    · subst b
      simp only [ite_true]
    · rw [ite_eq_right hab, ite_eq_right ((D.index i).injective.ne hab),
        dite_eq_right (fun hp => lt_irrefl i (hpos.mp hp).1)]
  · rw [D.radicalMatrix_apply_lower _ _ hji, ite_eq_right (D.index_lt_index_of_block_lt hji b a).ne',
      dite_eq_right (fun hp => hji.not_gt (hpos.mp hp).1)]

variable (S : BlockRefinement B)

/-- The fine and coarse inversion coordinates label the same matrix positions. -/
def refinedInversionCoordinatesEquiv :
    InversionCoordinates (B.flatten S) (refinedPermutation B S σ) ≃ InversionCoordinates B σ :=
  (inversionPositionEquiv (B.flatten S) (refinedPermutation B S σ)).trans <|
    (Equiv.subtypeEquivRight fun q => by rw [refined_blockPermutation B S σ]).trans
      (inversionPositionEquiv B σ).symm

/-- Refining the coordinates of the inversion radical does not change its matrix. -/
theorem refined_inversionRadical (x : InversionCoordinates B σ → F.Carrier) :
    inversionRadical (B.flatten S) (refinedPermutation B S σ)
        (x ∘ refinedInversionCoordinatesEquiv B σ S) =
      inversionRadical B σ x := by
  apply Units.ext
  ext r s
  rw [inversionRadical_apply, inversionRadical_apply]
  by_cases hrs : r = s
  · rw [ite_eq_left hrs, ite_eq_left hrs]
  · rw [ite_eq_right hrs, ite_eq_right hrs]
    have hpos : (r, s) ∈ permutationInversions N
        ((B.flatten S).blockPermutation (refinedPermutation B S σ)⁻¹).symm ↔
          (r, s) ∈ permutationInversions N (B.blockPermutation σ⁻¹).symm := by
      rw [refined_blockPermutation B S σ]
    by_cases hp : (r, s) ∈ permutationInversions N (B.blockPermutation σ⁻¹).symm
    · rw [dite_eq_left (hpos.mpr hp), dite_eq_left hp]
      apply congrArg x
      change (inversionPositionEquiv B σ).symm _ = (inversionPositionEquiv B σ).symm _
      apply congrArg (inversionPositionEquiv B σ).symm
      apply Subtype.ext
      let E := inversionPositionEquiv (B.flatten S) (refinedPermutation B S σ)
      change (E (E.symm ⟨(r, s), hpos.mpr hp⟩)).val = (r, s)
      exact congrArg Subtype.val
        (E.apply_symm_apply ⟨(r, s), hpos.mpr hp⟩)
    · rw [dite_eq_right (fun h => hp (hpos.mp h)), dite_eq_right hp]

/-- Relabelling the inversion coordinates preserves the product of the
one-dimensional coordinate measures. -/
theorem measurePreserving_refinedInversionCoordinates [MeasurableSpace F.Carrier]
    (μ : Measure F.Carrier) [SigmaFinite μ] :
    MeasurePreserving
      (fun x : InversionCoordinates B σ → F.Carrier => x ∘ refinedInversionCoordinatesEquiv B σ S)
      (Measure.pi fun _ : InversionCoordinates B σ => μ)
      (Measure.pi fun _ : InversionCoordinates (B.flatten S) (refinedPermutation B S σ) => μ) := by
  convert measurePreserving_piCongrLeft (fun _ => μ) (refinedInversionCoordinatesEquiv B σ S).symm
    using 1
  funext x k
  rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
  rfl

end Langlands.NormalizedIntertwining
