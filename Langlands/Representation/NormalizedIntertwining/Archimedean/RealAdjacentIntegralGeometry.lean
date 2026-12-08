import Langlands.Representation.NormalizedIntertwining.Archimedean.TransferCombinatorics
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonSphericalIntegral
import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentProjection
import Langlands.Representation.Archimedean.RealInductionStagesSlice
import Mathlib.Order.Interval.Finset.Fin

/-! The integration coordinates of a real adjacent block exchange in the merged slot. -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Geometric HarmonicAnalysis Langlands.Archimedean.InductionStages

set_option backward.isDefEq.respectTransparency false

namespace AdjacentIntegral

variable {N : ℕ} (B : BlockShape N) {i j : Fin B.length} (hij : i.val + 1 = j.val)

/-- The rank of the two consecutive blocks before the exchange. -/
abbrev pairShape : BlockShape (B.size i + B.size j) :=
  Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)

/-- The number of coordinates preceding the first exchanged block. -/
def offset (i : Fin B.length) : ℕ := (B.index i ⟨0, B.positive i⟩).val

local notation "a₀" => offset B i
local notation "r" => B.size i + B.size j
local notation "β" => adjacentMergedEmbedding B hij
local notation "Q" => pairShape B (i := i) (j := j)
local notation "σ" => Equiv.swap i j
local notation "σ₂" => Equiv.swap (0 : Fin 2) 1
local notation "τ" => coordinatePerm B σ
local notation "τ₂" => coordinatePerm Q σ₂

private theorem mergedEmbedding_val (x : Fin r) : (β x).val = a₀ + x.val := by
  have h := congrArg Fin.val (adjacentMergedEmbedding_first B hij ⟨0, B.positive i⟩)
  change (β (⟨0, by have := B.positive i; omega⟩ : Fin r)).val = a₀ at h
  generalize_proofs
  simp only [adjacentMergedEmbedding, Function.Embedding.trans_apply,
    finCongr_apply, BlockShape.index, Function.Embedding.coeFn_mk,
    BlockShape.indexEquiv, Equiv.trans_apply, Fin.val_cast, finSigmaFinEquiv_apply] at h ⊢
  change _ + 0 = a₀ at h
  rw [← h, add_zero]

include hij

/-- The full consecutive slot is contained in the ambient rank. -/
theorem bound : a₀ + r ≤ N := by
  have hr := B.positive i
  let x : Fin r := ⟨r - 1, by omega⟩
  have hx := (β x).isLt
  rw [mergedEmbedding_val] at hx
  change a₀ + (r - 1) < N at hx
  omega

private theorem mergedEmbedding_eq_idx (x : Fin r) : β x = idx (bound B hij) x :=
  Fin.ext (mergedEmbedding_val B hij x)

private theorem embedding_strictMono : StrictMono (β : Fin r → Fin N) := by
  intro x y h
  simpa only [Fin.lt_def, mergedEmbedding_val, Nat.add_lt_add_iff_left] using h

private theorem isMid_embedding (x : Fin r) : IsMid a₀ r (β x) := by
  rw [mergedEmbedding_eq_idx]
  exact isMid_idx _ _

private theorem not_isMid_of_block_ne {x : Fin N} (hx : ¬IsMid a₀ r x) :
    blockIndex B x ≠ i ∧ blockIndex B x ≠ j := by
  constructor
  · intro h
    obtain ⟨b, rfl⟩ := exists_index_of_blockIndex_eq B h
    rw [← adjacentMergedEmbedding_first B hij b] at hx
    exact hx (isMid_embedding B hij _)
  · intro h
    obtain ⟨b, rfl⟩ := exists_index_of_blockIndex_eq B h
    rw [← adjacentMergedEmbedding_second B hij b] at hx
    exact hx (isMid_embedding B hij _)

private theorem inversion_blocks (x y : Fin N) : x < y ∧ τ y < τ x ↔
    blockIndex B x = i ∧ blockIndex B y = j := by
  have hlt : i < j := Fin.lt_def.mpr (by omega)
  rw [and_congr_right (fun h => (mem_reversedPairs_of_lt h).symm),
    mem_reversedPairs_coordinatePerm_iff]
  change x < y ∧ (blockIndex B x, blockIndex B y) ∈ reversedPairs (simpleReflection i j) ↔ _
  rw [mem_reversedPairs_simpleReflection hij]
  constructor
  · rintro ⟨hxy, h | ⟨hx, hy⟩⟩
    · exact h
    · have hle := blockIndex_monotone B hxy.le
      rw [hx, hy] at hle
      exact (not_le_of_gt hlt hle).elim
  · rintro ⟨hx, hy⟩
    have h : blockIndex B x < blockIndex B y := by simpa only [hx, hy] using hlt
    exact ⟨(coordinate_lt_iff_of_blockIndex_ne B h.ne).2 h, Or.inl ⟨hx, hy⟩⟩

private theorem not_inversion_of_outside {x y : Fin N}
    (h : ¬IsMid a₀ r x ∨ ¬IsMid a₀ r y) : ¬(x < y ∧ τ y < τ x) := by
  rw [inversion_blocks B hij]
  rintro ⟨hx, hy⟩
  exact h.elim (fun h => (not_isMid_of_block_ne B hij h).1 hx)
    (fun h => (not_isMid_of_block_ne B hij h).2 hy)

private theorem apply_outside (x : Fin N) (hx : ¬IsMid a₀ r x) : τ x = x := by
  have h (y : Fin N) : τ y < τ x ↔ y < x := by
    constructor
    · intro hy
      rcases lt_trichotomy y x with hlt | rfl | hgt
      · exact hlt
      · exact (lt_irrefl _ hy).elim
      · exact (not_inversion_of_outside B hij (Or.inl hx) ⟨hgt, hy⟩).elim
    · intro hy
      rcases lt_trichotomy (τ y) (τ x) with hlt | he | hgt
      · exact hlt
      · exact (hy.ne ((τ).injective he)).elim
      · exact (not_inversion_of_outside B hij (Or.inr hx) ⟨hy, hgt⟩).elim
  have hset : (Finset.Iio x).map (τ : Equiv.Perm (Fin N)).toEmbedding = Finset.Iio (τ x) := by
    ext z
    obtain ⟨y, rfl⟩ := (τ : Equiv.Perm (Fin N)).surjective z
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.apply_eq_iff_eq,
      exists_eq_right, Finset.mem_Iio]
    exact (h y).symm
  exact Fin.ext (by simpa only [Finset.card_map, Fin.card_Iio] using
    (congrArg Finset.card hset).symm)

omit hij

private theorem permutedPair_index_first (x : Fin (B.size j)) :
    (permutedShape Q σ₂).index (0 : Fin 2) x =
      Fin.cast (Nat.add_comm (B.size j) (B.size i)) (x.castAdd (B.size i)) := by
  change (Shahidi.swappedTwoBlocks _ _ (B.positive i) (B.positive j)).index 0 x = _
  rw [Shahidi.swappedTwoBlocks_index, Shahidi.twoBlocks_index_first]

private theorem permutedPair_index_second (x : Fin (B.size i)) :
    (permutedShape Q σ₂).index (1 : Fin 2) x =
      Fin.cast (Nat.add_comm (B.size j) (B.size i)) (x.natAdd (B.size j)) := by
  change (Shahidi.swappedTwoBlocks _ _ (B.positive i) (B.positive j)).index 1 x = _
  rw [Shahidi.swappedTwoBlocks_index, Shahidi.twoBlocks_index_second]

include hij

set_option maxHeartbeats 900000 in
private theorem symm_apply_embedding (x : Fin r) : (τ).symm (β x) = β ((τ₂).symm x) := by
  obtain ⟨x, rfl⟩ := (finCongr (Nat.add_comm (B.size j) (B.size i))).surjective x
  simp only [finCongr_apply]
  induction x using Fin.addCases
  · rename_i b
    rw [adjacentMergedEmbedding_swappedFirst, ← permutedPair_index_first B b]
    change (B.blockPermutation σ⁻¹).symm ((B.permute σ⁻¹).index i _) =
      β (((Q).blockPermutation σ₂⁻¹).symm (((Q).permute σ₂⁻¹).index (0 : Fin 2) b))
    rw [B.blockPermutation_symm_index, (Q).blockPermutation_symm_index]
    have h : (Equiv.swap i j : Equiv.Perm (Fin B.length))⁻¹ i = j := by
      change (Equiv.swap i j).symm i = j
      rw [Equiv.symm_swap, Equiv.swap_apply_left]
    rw [show (Q).index (σ₂⁻¹ 0) b = b.natAdd (B.size i) from
      (Shahidi.twoBlocks_index_second (B.positive i) (B.positive j) b)]
    rw [adjacentMergedEmbedding_second]
    exact Fin.ext (by
      simp only [BlockShape.index, Function.Embedding.coeFn_mk, BlockShape.indexEquiv,
        Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
      exact congrArg (fun k : Fin B.length =>
        (∑ x : Fin k.val, B.size (Fin.castLE k.isLt.le x)) + b.val) h)
  · rename_i b
    rw [adjacentMergedEmbedding_swappedSecond, ← permutedPair_index_second B b]
    change (B.blockPermutation σ⁻¹).symm ((B.permute σ⁻¹).index j _) =
      β (((Q).blockPermutation σ₂⁻¹).symm (((Q).permute σ₂⁻¹).index (1 : Fin 2) b))
    rw [B.blockPermutation_symm_index, (Q).blockPermutation_symm_index]
    have h : (Equiv.swap i j : Equiv.Perm (Fin B.length))⁻¹ j = i := by
      change (Equiv.swap i j).symm j = i
      rw [Equiv.symm_swap, Equiv.swap_apply_right]
    rw [show (Q).index (σ₂⁻¹ 1) b = b.castAdd (B.size j) from
      (Shahidi.twoBlocks_index_first (B.positive i) (B.positive j) b)]
    rw [adjacentMergedEmbedding_first]
    exact Fin.ext (by
      simp only [BlockShape.index, Function.Embedding.coeFn_mk, BlockShape.indexEquiv,
        Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
      exact congrArg (fun k : Fin B.length =>
        (∑ x : Fin k.val, B.size (Fin.castLE k.isLt.le x)) + b.val) h)

private theorem apply_embedding (x : Fin r) : τ (β x) = β (τ₂ x) := by
  apply (τ : Equiv.Perm (Fin N)).symm.injective
  rw [Equiv.symm_apply_apply, symm_apply_embedding B hij, Equiv.symm_apply_apply]

private theorem symm_apply_outside (x : Fin N) (hx : ¬IsMid a₀ r x) : (τ).symm x = x :=
  (τ).symm_apply_eq.mpr (apply_outside B hij x hx).symm

private theorem root_embedding_iff (x y : Fin r) :
    IsInversionRoot τ (β x, β y) ↔ IsInversionRoot τ₂ (x, y) := by
  change (β x < β y ∧ (τ).symm (β y) < (τ).symm (β x)) ↔
    (x < y ∧ (τ₂).symm y < (τ₂).symm x)
  simp only [symm_apply_embedding B hij, (embedding_strictMono B hij).lt_iff_lt]

private theorem not_root_of_outside {x y : Fin N}
    (h : ¬IsMid a₀ r x ∨ ¬IsMid a₀ r y) : ¬IsInversionRoot τ (x, y) := by
  rintro ⟨hl, hr⟩
  change (τ).symm y < (τ).symm x at hr
  have hn : ¬IsMid a₀ r ((τ).symm y) ∨ ¬IsMid a₀ r ((τ).symm x) := by
    rcases h with hx | hy
    · exact Or.inr (by rwa [symm_apply_outside B hij x hx])
    · exact Or.inl (by rwa [symm_apply_outside B hij y hy])
  apply not_inversion_of_outside B hij hn
  exact ⟨hr, by simpa only [Equiv.apply_symm_apply] using hl⟩

private theorem exists_embedding {x : Fin N} (hx : IsMid a₀ r x) : ∃ b, x = β b := by
  simpa only [mergedEmbedding_eq_idx B hij] using exists_idx_of_isMid (bound B hij) hx

private def rootEquiv : InversionRoot τ₂ ≃ InversionRoot τ := by
  refine Equiv.ofBijective (fun z =>
    ⟨(β z.1.1, β z.1.2), (root_embedding_iff B hij _ _).mpr z.2⟩) ⟨?_, ?_⟩
  · intro x y he
    apply Subtype.ext
    exact Prod.ext ((β).injective (congrArg (fun z : InversionRoot τ => z.1.1) he))
      ((β).injective (congrArg (fun z : InversionRoot τ => z.1.2) he))
  · rintro ⟨⟨x, y⟩, h⟩
    have hx : IsMid a₀ r x := by
      by_contra hn
      exact not_root_of_outside B hij (Or.inl hn) h
    have hy : IsMid a₀ r y := by
      by_contra hn
      exact not_root_of_outside B hij (Or.inr hn) h
    obtain ⟨a, rfl⟩ := exists_embedding B hij hx
    obtain ⟨b, rfl⟩ := exists_embedding B hij hy
    exact ⟨⟨(a, b), (root_embedding_iff B hij _ _).mp h⟩, rfl⟩

/-- Reindex the two-block inversion coordinates as coordinates of the ambient exchange. -/
def coordinateEquiv : InversionCoordinates Q σ₂ ≃ InversionCoordinates B σ :=
  (Unnormalized.inversionCoordinatesEquiv Q σ₂).trans
    ((rootEquiv B hij).trans (Unnormalized.inversionCoordinatesEquiv B σ).symm)

/-- This coordinate relabeling preserves the product of a fixed measure on the field. -/
theorem measurePreserving_coordinateEquiv (ν : MeasureTheory.Measure ℝ) [MeasureTheory.SigmaFinite ν] :
    MeasureTheory.MeasurePreserving
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (coordinateEquiv B hij))
      (MeasureTheory.Measure.pi fun _ => ν) (MeasureTheory.Measure.pi fun _ => ν) :=
  MeasureTheory.measurePreserving_piCongrLeft (fun _ => ν) (coordinateEquiv B hij)

private theorem exponent_embedding (x : Fin r) : titsExponent τ (β x) = titsExponent τ₂ x := by
  classical
  unfold titsExponent
  have hset : ((Finset.univ.filter fun y => x < y ∧ τ₂ y < τ₂ x).map β) =
      Finset.univ.filter (fun y => β x < y ∧ τ y < τ (β x)) := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa only [apply_embedding B hij, (embedding_strictMono B hij).lt_iff_lt] using hz
    · intro hy
      have hm : IsMid a₀ r y := by
        by_contra hn
        exact not_inversion_of_outside B hij (Or.inr hn) hy
      obtain ⟨z, rfl⟩ := exists_embedding B hij hm
      refine ⟨z, ?_, rfl⟩
      simpa only [apply_embedding B hij, (embedding_strictMono B hij).lt_iff_lt] using hy
  rw [← hset, Finset.card_map]

private theorem exponent_outside (x : Fin N) (hx : ¬IsMid a₀ r x) : titsExponent τ x = 0 := by
  unfold titsExponent
  rw [Finset.card_eq_zero]
  exact Finset.filter_eq_empty_iff.mpr fun y _ hy =>
    not_inversion_of_outside B hij (Or.inl hx) hy

omit hij in
private theorem lift_entry {n : ℕ} (u : Equiv.Perm (Fin n)) (x y : Fin n) :
    titsLift ℝ u x y = if u y = x then (-1 : ℝ) ^ titsExponent u y else 0 := by
  change (((permutation n ℝ u).val : Matrix _ _ ℝ) *
    Matrix.diagonal (fun j => (-1 : ℝ) ^ titsExponent u j)) x y = _
  rw [Matrix.mul_diagonal]
  change permutation n ℝ u x y * (-1 : ℝ) ^ titsExponent u y = _
  rw [permutation_entry]
  split_ifs <;> simp

private theorem lift_eq_embedding :
    weylRepresentative ℝ B σ = blockEmb (bound B hij) (weylRepresentative ℝ Q σ₂) := by
  apply Matrix.GeneralLinearGroup.ext
  intro x y
  change titsLift ℝ τ x y = blockMat N a₀ r (titsLift ℝ τ₂).val x y
  by_cases hy : IsMid a₀ r y
  · by_cases hx : IsMid a₀ r x
    · obtain ⟨v, rfl⟩ := exists_embedding B hij hx
      obtain ⟨w, rfl⟩ := exists_embedding B hij hy
      have h := blockMat_apply_idx (bound B hij) (titsLift ℝ τ₂).val v w
      rw [← mergedEmbedding_eq_idx B hij, ← mergedEmbedding_eq_idx B hij] at h
      rw [h, lift_entry, lift_entry, apply_embedding B hij, exponent_embedding B hij]
      exact if_congr (β).injective.eq_iff rfl rfl
    · rw [blockMat_apply_of_not_isMid_left _ hx y, lift_entry, Matrix.one_apply]
      obtain ⟨w, rfl⟩ := exists_embedding B hij hy
      have h₁ : β (τ₂ w) ≠ x := fun hw => hx (hw ▸ isMid_embedding B hij _)
      have h₂ : x ≠ β w := fun hw => hx (hw.symm ▸ isMid_embedding B hij _)
      rw [apply_embedding B hij, ite_eq_right h₁, ite_eq_right h₂]
  · rw [blockMat_apply_of_not_isMid_right _ x hy, lift_entry, apply_outside B hij y hy,
      exponent_outside B hij y hy, pow_zero, Matrix.one_apply]
    exact if_congr eq_comm rfl rfl

private theorem rootRadical_eq_embedding (X : InversionRoot τ₂ → ℝ) :
    ((inversionCoordinates τ).symm (X ∘ (rootEquiv B hij).symm)).val =
      blockEmb (bound B hij) ((inversionCoordinates τ₂).symm X).val := by
  apply Matrix.GeneralLinearGroup.ext
  intro x y
  change ((inversionCoordinates τ).symm (X ∘ (rootEquiv B hij).symm)).val x y =
    blockMat N a₀ r ((inversionCoordinates τ₂).symm X).val.val x y
  by_cases hy : IsMid a₀ r y
  · by_cases hx : IsMid a₀ r x
    · obtain ⟨v, rfl⟩ := exists_embedding B hij hx
      obtain ⟨w, rfl⟩ := exists_embedding B hij hy
      have h := blockMat_apply_idx (bound B hij) ((inversionCoordinates τ₂).symm X).val.val v w
      rw [← mergedEmbedding_eq_idx B hij, ← mergedEmbedding_eq_idx B hij] at h
      rw [h, inversionCoordinates_symm_entry, inversionCoordinates_symm_entry]
      by_cases hw : IsInversionRoot τ₂ (v, w)
      · rw [dite_eq_left ((root_embedding_iff B hij _ _).mpr hw), dite_eq_left hw]
        exact congrArg X ((rootEquiv B hij).symm_apply_apply ⟨(v, w), hw⟩)
      · rw [dite_eq_right (fun h => hw ((root_embedding_iff B hij _ _).mp h)), dite_eq_right hw]
        exact if_congr (β).injective.eq_iff rfl rfl
    · rw [blockMat_apply_of_not_isMid_left _ hx y, inversionCoordinates_symm_entry,
        dite_eq_right (not_root_of_outside B hij (Or.inl hx)), Matrix.one_apply]
  · rw [blockMat_apply_of_not_isMid_right _ x hy, inversionCoordinates_symm_entry,
      dite_eq_right (not_root_of_outside B hij (Or.inr hy)), Matrix.one_apply]

/-- The signed Weyl element and inversion radical of the two-block exchange give the
ambient integral argument by the consecutive block embedding. -/
theorem inversionIntegralArgument_eq (x : InversionCoordinates Q σ₂ → ℝ)
    (g : Langlands.GeneralLinear N ℝ) :
    inversionIntegralArgument (B := B) σ
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) (coordinateEquiv B hij) x) g =
    blockEmb (bound B hij) (inversionIntegralArgument (B := Q) σ₂ x 1) * g := by
  unfold inversionIntegralArgument
  rw [mul_one, map_mul, map_inv, lift_eq_embedding B hij]
  congr 2
  let X := x ∘ (Unnormalized.inversionCoordinatesEquiv Q σ₂).symm
  have hx : x = fun c => X (Unnormalized.inversionCoordinatesEquiv Q σ₂ c) :=
    funext fun c => congrArg x ((Unnormalized.inversionCoordinatesEquiv Q σ₂).symm_apply_apply c).symm
  conv_rhs => rw [hx, inversionRadical_eq_inversionCoordinates_symm]
  have he : MeasurableEquiv.piCongrLeft (fun _ => ℝ) (coordinateEquiv B hij) x =
      fun c => (X ∘ (rootEquiv B hij).symm) (Unnormalized.inversionCoordinatesEquiv B σ c) := by
    funext c
    obtain ⟨b, rfl⟩ := (coordinateEquiv B hij).surjective c
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    change x b = x ((Unnormalized.inversionCoordinatesEquiv Q σ₂).symm
      ((rootEquiv B hij).symm ((Unnormalized.inversionCoordinatesEquiv B σ)
        ((Unnormalized.inversionCoordinatesEquiv B σ).symm
          ((rootEquiv B hij) ((Unnormalized.inversionCoordinatesEquiv Q σ₂) b))))))
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [he, inversionRadical_eq_inversionCoordinates_symm, rootRadical_eq_embedding B hij]

omit hij

private theorem abs_det_titsLift {n : ℕ} (u : Equiv.Perm (Fin n)) :
    |(titsLift ℝ u).val.det| = 1 := by
  simp only [titsLift, Units.val_mul, Matrix.det_mul, abs_mul, permutation_coe,
    Matrix.det_permutation, abs_unit_intCast, one_mul]
  change |(Matrix.diagonal fun k => (-1 : ℝ) ^ titsExponent u k).det| = 1
  simp [Matrix.det_diagonal, Finset.abs_prod]

/-- Every integration point of the two-block exchange has determinant of absolute value one. -/
theorem abs_det_pairArgument (x : InversionCoordinates Q σ₂ → ℝ) :
    |(inversionIntegralArgument (B := Q) σ₂ x 1).val.det| = 1 := by
  unfold inversionIntegralArgument
  rw [mul_one, Units.val_mul, Matrix.det_mul, abs_mul]
  have hr : (inversionRadical ℝ Q σ₂ x).val.det = 1 := BlockShape.det_radicalMatrix _ _ _
  rw [hr, abs_one, mul_one]
  let w := weylRepresentative ℝ Q σ₂
  change |(w⁻¹).val.det| = 1
  have hw : |w.val.det| = 1 := abs_det_titsLift _
  calc
    |(w⁻¹).val.det| = |(w⁻¹).val.det| * |w.val.det| := by rw [hw, mul_one]
    _ = |(w⁻¹ * w).val.det| := by rw [Units.val_mul, Matrix.det_mul, abs_mul]
    _ = 1 := by simp

end AdjacentIntegral
end Langlands.NormalizedIntertwining.Archimedean
