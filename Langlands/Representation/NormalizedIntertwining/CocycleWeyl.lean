import Langlands.Representation.NormalizedIntertwining.Basic
import Langlands.Group.GL.InversionRoots
import Langlands.Group.GL.PermutationInversionComposition

/-! # Signed Weyl representatives in length-additive products -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric CuspidalSupport

universe uF

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
variable {N : ℕ} (B : BlockShape N)

/-- The permutation of the matrix indices underlying `weylRepresentative`. -/
abbrev coordinatePerm (σ : Equiv.Perm (Fin B.length)) : Equiv.Perm (Fin N) :=
  B.blockPermutation σ⁻¹

theorem coordinatePerm_mul (σ τ : Equiv.Perm (Fin B.length)) :
    coordinatePerm B (τ * σ) =
      coordinatePerm (permutedShape B σ) τ * coordinatePerm B σ := by
  apply inv_injective
  apply Equiv.ext
  intro k
  obtain ⟨⟨j, a⟩, rfl⟩ := (permutedShape B (τ * σ)).indexEquiv.surjective k
  change (coordinatePerm B (τ * σ)).symm ((permutedShape B (τ * σ)).index j a) =
    (coordinatePerm B σ).symm
      ((coordinatePerm (permutedShape B σ) τ).symm
        ((permutedShape (permutedShape B σ) τ).index j a))
  exact (B.blockPermutation_symm_index (τ * σ)⁻¹ j a).trans
    (((congrArg (coordinatePerm B σ).symm
      ((permutedShape B σ).blockPermutation_symm_index τ⁻¹ j a)).trans
        (B.blockPermutation_symm_index σ⁻¹ (τ⁻¹ j) a)).symm)

theorem blockIndex_coordinatePerm (σ : Equiv.Perm (Fin B.length)) (a : Fin N) :
    blockIndex (permutedShape B σ) (coordinatePerm B σ a) = σ (blockIndex B a) := by
  simpa only [coordinatePerm, show σ⁻¹ = σ.symm from rfl, Equiv.symm_symm] using
    blockIndex_blockPermutation B σ⁻¹ a

theorem blockIndex_coordinatePerm_symm (σ : Equiv.Perm (Fin B.length)) (a : Fin N) :
    blockIndex B ((coordinatePerm B σ).symm a) =
      σ.symm (blockIndex (permutedShape B σ) a) := by
  apply σ.injective
  rw [← blockIndex_coordinatePerm, Equiv.apply_symm_apply]
  exact (σ.apply_symm_apply (blockIndex (permutedShape B σ) a)).symm

theorem coordinate_lt_iff_of_blockIndex_ne {a b : Fin N}
    (h : blockIndex B a ≠ blockIndex B b) :
    a < b ↔ blockIndex B a < blockIndex B b := by
  refine ⟨fun hab => lt_of_le_of_ne (blockIndex_monotone B hab.le) h, ?_⟩
  intro hab
  exact lt_of_not_ge fun hba => (not_le_of_gt hab) (blockIndex_monotone B hba)

theorem mem_reversedPairs_coordinatePerm_iff (σ : Equiv.Perm (Fin B.length))
    (a b : Fin N) :
    (a, b) ∈ reversedPairs (coordinatePerm B σ) ↔
      (blockIndex B a, blockIndex B b) ∈ reversedPairs σ := by
  by_cases hab : blockIndex B a = blockIndex B b
  · have hm := (isMinimalRepresentative_iff _ _ _).mp
      (isMinimalRepresentative_blockPermutation B σ⁻¹)
    rw [mem_reversedPairs, mem_reversedPairs, hab]
    simp only [ne_eq, not_true_eq_false, false_and, iff_false]
    rintro ⟨hne, ho⟩
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact lt_asymm (hm.1 a b hab hlt) (ho.mp hlt)
    · exact (not_lt_of_gt hlt) (ho.mpr (hm.1 b a hab.symm hlt))
  · have hab' : a ≠ b := fun h => hab (congrArg (blockIndex B) h)
    have ht : blockIndex (permutedShape B σ) (coordinatePerm B σ b) ≠
        blockIndex (permutedShape B σ) (coordinatePerm B σ a) := by
      rw [blockIndex_coordinatePerm, blockIndex_coordinatePerm]
      exact σ.injective.ne (Ne.symm hab)
    rw [mem_reversedPairs, mem_reversedPairs]
    simp only [coordinate_lt_iff_of_blockIndex_ne B hab,
      coordinate_lt_iff_of_blockIndex_ne _ ht, blockIndex_coordinatePerm, hab, hab',
      ne_eq, not_false_eq_true, true_and]
    exact Iff.rfl

theorem isInversionRoot_coordinatePerm_iff (σ : Equiv.Perm (Fin B.length)) (a b : Fin N) :
    IsInversionRoot (coordinatePerm B σ) (a, b) ↔
      IsInversionRoot σ (blockIndex (permutedShape B σ) a, blockIndex (permutedShape B σ) b) := by
  let C := permutedShape B σ
  change a < b ∧ (coordinatePerm B σ).symm b < (coordinatePerm B σ).symm a ↔
    blockIndex C a < blockIndex C b ∧ σ.symm (blockIndex C b) < σ.symm (blockIndex C a)
  by_cases hab : blockIndex C a = blockIndex C b
  · have hm := (isMinimalRepresentative_iff _ _ _).mp
      (isMinimalRepresentative_blockPermutation B σ⁻¹)
    rw [hab]
    simp only [lt_irrefl, false_and, iff_false]
    exact fun h => lt_asymm (hm.2 a b hab h.1) h.2
  · have hn : blockIndex B ((coordinatePerm B σ).symm b) ≠
        blockIndex B ((coordinatePerm B σ).symm a) := by
      rw [blockIndex_coordinatePerm_symm, blockIndex_coordinatePerm_symm]
      exact σ.symm.injective.ne (Ne.symm hab)
    rw [coordinate_lt_iff_of_blockIndex_ne C hab, coordinate_lt_iff_of_blockIndex_ne B hn,
      blockIndex_coordinatePerm_symm, blockIndex_coordinatePerm_symm]

theorem titsExponent_coordinatePerm_eq_of_blockIndex_eq (σ : Equiv.Perm (Fin B.length))
    {a b : Fin N} (hab : blockIndex B a = blockIndex B b) :
    titsExponent (coordinatePerm B σ) a = titsExponent (coordinatePerm B σ) b := by
  have inv_iff (i j : Fin N) :
      i < j ∧ coordinatePerm B σ j < coordinatePerm B σ i ↔
        blockIndex B i < blockIndex B j ∧ (blockIndex B i, blockIndex B j) ∈ reversedPairs σ := by
    refine (and_congr_right fun h => (mem_reversedPairs_of_lt h).symm).trans ?_
    rw [mem_reversedPairs_coordinatePerm_iff]
    by_cases hij : blockIndex B i = blockIndex B j
    · simp [hij, mem_reversedPairs]
    · rw [coordinate_lt_iff_of_blockIndex_ne B hij]
  unfold titsExponent
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, inv_iff, hab]

theorem coordinatePerm_length_additive {σ τ : Equiv.Perm (Fin B.length)}
    (h : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ) :
    permutationInversionCount N
        (coordinatePerm (permutedShape B σ) τ * coordinatePerm B σ) =
      permutationInversionCount N (coordinatePerm (permutedShape B σ) τ) +
        permutationInversionCount N (coordinatePerm B σ) := by
  let x := coordinatePerm (permutedShape B σ) τ
  let y := coordinatePerm B σ
  have hd : Disjoint (reversedPairs y) (transportedReversedPairs x y) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hy hx
    have hσ := (mem_reversedPairs_coordinatePerm_iff B σ a b).mp hy
    simp only [transportedReversedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hτ := (mem_reversedPairs_coordinatePerm_iff (permutedShape B σ) τ (y a) (y b)).mp hx
    rw [show y = coordinatePerm B σ from rfl, blockIndex_coordinatePerm,
      blockIndex_coordinatePerm] at hτ
    exact not_mem_reversedPairs_of_add h hσ hτ
  have hc := card_reversedPairs_mul_add x y
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd, Finset.card_empty,
    card_reversedPairs, card_reversedPairs, card_reversedPairs] at hc
  change permutationInversionCount N (x * y) =
    permutationInversionCount N x + permutationInversionCount N y
  omega

private theorem titsExponent_mul {n : ℕ} {x y : Equiv.Perm (Fin n)}
    (h : permutationInversionCount n (x * y) =
      permutationInversionCount n x + permutationInversionCount n y) (i : Fin n) :
    titsExponent (x * y) i = titsExponent x (y i) + titsExponent y i := by
  let A := Finset.univ.filter fun j => i < j ∧ y j < y i
  let C := (Finset.univ.filter fun k => y i < k ∧ x k < x (y i)).map y.symm.toEmbedding
  obtain ⟨hs, hd⟩ := permutationInversions_mul_of_length_additive x y h
  have hc : ∀ j, j ∈ C ↔
      (i, j) ∈ (permutationInversions n x).map (permutationOnPairs y.symm).toEmbedding := by
    intro j
    simp only [C, Finset.mem_map_equiv, Equiv.symm_symm, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_permutationInversions_iff]
    rfl
  have ha : ∀ j, j ∈ A ↔ (i, j) ∈ permutationInversions n y := by
    intro j
    simp [A, mem_permutationInversions_iff]
  have he : Finset.univ.filter (fun j => i < j ∧ (x * y) j < (x * y) i) = A ∪ C := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ha, hc]
    rw [← mem_permutationInversions_iff n (x * y) (i, j), hs, Finset.mem_union]
  have hac : Disjoint A C := Finset.disjoint_left.mpr fun j hA hC =>
    Finset.disjoint_left.mp hd ((ha _).mp hA) ((hc _).mp hC)
  unfold titsExponent
  rw [he, Finset.card_union_of_disjoint hac, add_comm]
  dsimp only [C, A]
  rw [Finset.card_map]

variable (F)

private theorem titsSign_mul_entry {n : ℕ} (w : Equiv.Perm (Fin n))
    (g : GeneralLinear n F.Carrier) (i j : Fin n) :
    (titsSign F w * g) i j = (-1 : F.Carrier) ^ titsExponent w i * g i j := by
  exact Matrix.diagonal_mul _ _ _ _

private theorem mul_titsSign_entry {n : ℕ} (w : Equiv.Perm (Fin n))
    (g : GeneralLinear n F.Carrier) (i j : Fin n) :
    (g * titsSign F w) i j = g i j * (-1 : F.Carrier) ^ titsExponent w j := by
  exact Matrix.mul_diagonal _ _ _ _

theorem titsSign_inv {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (titsSign F w)⁻¹ = titsSign F w :=
  Units.ext rfl

theorem titsSign_conj_entry {n : ℕ} (w : Equiv.Perm (Fin n))
    (g : GeneralLinear n F.Carrier) (i j : Fin n) :
    (titsSign F w * g * (titsSign F w)⁻¹) i j =
      (-1 : F.Carrier) ^ (titsExponent w i + titsExponent w j) * g i j := by
  rw [titsSign_inv, mul_titsSign_entry, titsSign_mul_entry, pow_add]
  ring

theorem titsLift_mul_of_length_additive {n : ℕ} {x y : Equiv.Perm (Fin n)}
    (h : permutationInversionCount n (x * y) =
      permutationInversionCount n x + permutationInversionCount n y) :
    titsLift F (x * y) = titsLift F x * titsLift F y := by
  unfold titsLift
  rw [map_mul]
  apply Units.ext
  ext i j
  change ((permutation n F.Carrier x * permutation n F.Carrier y) * titsSign F (x * y)) i j =
    ((permutation n F.Carrier x * titsSign F x) *
      (permutation n F.Carrier y * titsSign F y)) i j
  rw [mul_titsSign_entry, permutation_mul_entry, mul_assoc (permutation n F.Carrier x),
    permutation_mul_entry, titsSign_mul_entry, mul_titsSign_entry, permutation_entry]
  simp only [ite_mul, mul_ite, one_mul, zero_mul, mul_zero]
  split_ifs with hij
  · rw [titsExponent_mul h, pow_add, hij]
  · rfl

theorem weylRepresentative_mul_of_length_additive {σ τ : Equiv.Perm (Fin B.length)}
    (h : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ) :
    weylRepresentative B (τ * σ) = weylRepresentative (permutedShape B σ) τ *
      weylRepresentative (F := F) B σ := by
  change titsLift F (coordinatePerm B (τ * σ)) =
    titsLift F (coordinatePerm (permutedShape B σ) τ) * titsLift F (coordinatePerm B σ)
  rw [coordinatePerm_mul, titsLift_mul_of_length_additive F (coordinatePerm_length_additive B h)]

end Langlands.NormalizedIntertwining
