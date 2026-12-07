import Langlands.Representation.NormalizedIntertwining.CocycleWeyl
import Langlands.Representation.Geometric.WeylUniquenessProof
import Langlands.Group.GL.BlockIwahoriDefinitions

/-! # The Weyl lift of an adjacent block transposition -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric

universe uF

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {N : ℕ} (B : BlockShape N) {i j : Fin B.length}

/-- In the order before an adjacent swap, only the pair of exchanged blocks is an inversion. -/
theorem permutationInversions_adjacent (hij : i.val + 1 = j.val) :
    permutationInversions B.length (Equiv.swap i j) = {(i, j)} := by
  have hlt : i < j := by
    change i.val < j.val
    omega
  ext ⟨a, b⟩
  rw [mem_permutationInversions_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hab, hs⟩
    have hr : (a, b) ∈ reversedPairs (simpleReflection i j) :=
      (mem_reversedPairs_of_lt hab).2 hs
    rcases (mem_reversedPairs_simpleReflection hij).1 hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (lt_asymm hlt hab).elim
  · rintro heq
    cases heq
    exact ⟨hlt, by simpa only [Equiv.swap_apply_right, Equiv.swap_apply_left] using hlt⟩

private theorem coordinate_inversion_adjacent (hij : i.val + 1 = j.val) (a b : Fin N) :
    a < b ∧ coordinatePerm B (Equiv.swap i j) b < coordinatePerm B (Equiv.swap i j) a ↔
      blockIndex B a = i ∧ blockIndex B b = j := by
  have hlt : i < j := by
    change i.val < j.val
    omega
  rw [and_congr_right (fun h => (mem_reversedPairs_of_lt h).symm),
    mem_reversedPairs_coordinatePerm_iff]
  change a < b ∧ (blockIndex B a, blockIndex B b) ∈ reversedPairs (simpleReflection i j) ↔ _
  rw [mem_reversedPairs_simpleReflection hij]
  constructor
  · rintro ⟨hab, h | ⟨ha, hb⟩⟩
    · exact h
    · have hle := blockIndex_monotone B hab.le
      rw [ha, hb] at hle
      exact (not_le_of_gt hlt hle).elim
  · rintro ⟨ha, hb⟩
    have h : blockIndex B a < blockIndex B b := by rw [ha, hb]; exact hlt
    exact ⟨(coordinate_lt_iff_of_blockIndex_ne B h.ne).2 h, Or.inl ⟨ha, hb⟩⟩

private theorem card_blockIndex (k : Fin B.length) :
    (Finset.univ.filter fun a : Fin N => blockIndex B a = k).card = B.size k := by
  classical
  let e : Fin (B.size k) ≃ {a : Fin N // blockIndex B a = k} :=
    Equiv.ofBijective (fun b => ⟨B.index k b, blockIndex_index B k b⟩) (by
      constructor
      · intro a b hab
        exact (B.index k).injective (congrArg Subtype.val hab)
      · rintro ⟨a, ha⟩
        obtain ⟨b, hb⟩ := exists_index_of_blockIndex_eq B ha
        exact ⟨b, Subtype.ext hb⟩)
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_fin]

private theorem titsExponent_adjacent (hij : i.val + 1 = j.val) (a : Fin N) :
    titsExponent (coordinatePerm B (Equiv.swap i j)) a =
      if blockIndex B a = i then B.size j else 0 := by
  simp only [titsExponent, coordinate_inversion_adjacent B hij]
  by_cases ha : blockIndex B a = i
  · simpa only [ha, true_and, ite_true] using card_blockIndex B j
  · simp [ha]

/-- The block scalars multiplying the permutation matrix on the right in an adjacent lift. -/
def adjacentLiftSigns (i j k : Fin B.length) : F.Carrierˣ :=
  (-1) ^ (if k = i then B.size j else 0)

/-- In an adjacent lift only the first of the swapped source blocks carries a sign. -/
theorem weylRepresentative_adjacent (hij : i.val + 1 = j.val) :
    weylRepresentative (F := F) B (Equiv.swap i j) =
      permutation N F.Carrier (coordinatePerm B (Equiv.swap i j)) *
        B.blockScalar F.Carrier (adjacentLiftSigns (F := F) B i j) := by
  change titsLift F (coordinatePerm B (Equiv.swap i j)) = _
  rw [titsLift, mul_right_inj]
  apply Units.ext
  rw [B.coe_blockScalar]
  change Matrix.diagonal _ = Matrix.diagonal _
  congr 1
  funext a
  rw [titsExponent_adjacent B hij]
  change (-1 : F.Carrier) ^ (if blockIndex B a = i then B.size j else 0) =
    ((adjacentLiftSigns (F := F) B i j (blockIndex B a) : F.Carrierˣ) : F.Carrier)
  simp only [adjacentLiftSigns, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

private theorem titsLift_inv_mul_entry {n : ℕ} (w : Equiv.Perm (Fin n)) (a b : Fin n) :
    (titsLift F w⁻¹ * titsLift F w) a b =
      if a = b then (-1 : F.Carrier) ^ (titsExponent w b + titsExponent w⁻¹ (w b)) else 0 := by
  have hleft (g : GeneralLinear n F.Carrier) (k l : Fin n) :
      (titsSign F w⁻¹ * g) k l =
        (-1 : F.Carrier) ^ titsExponent w⁻¹ k * g k l :=
    Matrix.diagonal_mul _ _ _ _
  have hright (g : GeneralLinear n F.Carrier) (k l : Fin n) :
      (g * titsSign F w) k l = g k l * (-1 : F.Carrier) ^ titsExponent w l :=
    Matrix.mul_diagonal _ _ _ _
  rw [titsLift, titsLift, mul_assoc (permutation n F.Carrier w⁻¹), permutation_mul_entry,
    inv_inv, hleft, hright, permutation_entry]
  by_cases h : a = b
  · subst a
    simp [pow_add, mul_comm]
  · simp [h, Ne.symm h]

/-- Swapping two adjacent blocks and swapping them back with the signed Weyl lifts is diagonal.
On the two exchanged blocks its entries are respectively `(-1)^N_j` and `(-1)^N_i`. -/
theorem weylRepresentative_adjacent_square_entry (hij : i.val + 1 = j.val) (a b : Fin N) :
    (weylRepresentative (F := F) (permutedShape B (Equiv.swap i j)) (Equiv.swap i j) *
      weylRepresentative (F := F) B (Equiv.swap i j)) a b =
      if a = b then
        (-1 : F.Carrier) ^ ((if blockIndex B b = i then B.size j else 0) +
          (if blockIndex B b = j then B.size i else 0))
      else 0 := by
  let t := Equiv.swap i j
  let C := permutedShape B t
  let w := coordinatePerm B t
  have h₁ : coordinatePerm B (1 : Equiv.Perm (Fin B.length)) = 1 := by
    apply inv_injective
    apply Equiv.ext
    intro a
    obtain ⟨⟨k, c⟩, rfl⟩ := B.indexEquiv.surjective a
    exact B.blockPermutation_symm_index (1 : Equiv.Perm (Fin B.length)) k c
  have hw : coordinatePerm C t = w⁻¹ := by
    have h := coordinatePerm_mul B t t
    rw [show t * t = 1 from Equiv.swap_mul_self _ _, h₁] at h
    exact eq_inv_of_mul_eq_one_left h.symm
  have hsize : C.size j = B.size i := by
    change B.size (t⁻¹ j) = B.size i
    simp [t]
  have hswap (k : Fin B.length) : t k = i ↔ k = j := by
    constructor
    · intro hk
      apply t.injective
      exact hk.trans (Equiv.swap_apply_right i j).symm
    · intro hk
      exact (congrArg t hk).trans (Equiv.swap_apply_right i j)
  let k : Fin B.length := blockIndex C (w b)
  have hblock : k = t (blockIndex B b) := blockIndex_coordinatePerm B t b
  have hfirst : titsExponent w b = if blockIndex B b = i then B.size j else 0 :=
    titsExponent_adjacent B hij b
  have hsecond : titsExponent w⁻¹ (w b) = if blockIndex B b = j then B.size i else 0 := calc
    _ = titsExponent (coordinatePerm C t) (w b) :=
      congrArg (fun x => titsExponent x (w b)) hw.symm
    _ = if k = i then C.size j else 0 :=
      titsExponent_adjacent C hij (w b)
    _ = _ := by simp only [hblock, hswap, hsize]
  change (titsLift F (coordinatePerm C t) * titsLift F w) a b = _
  rw [hw, titsLift_inv_mul_entry, hfirst, hsecond]

/-- The signs of the adjacent square, indexed by blocks of the source Levi. -/
def adjacentSquareSigns (i j k : Fin B.length) : F.Carrierˣ :=
  (-1) ^ ((if k = i then B.size j else 0) + (if k = j then B.size i else 0))

/-- The product of the opposite adjacent lifts is a block scalar of the source Levi. -/
theorem weylRepresentative_adjacent_square (hij : i.val + 1 = j.val) :
    weylRepresentative (F := F) (permutedShape B (Equiv.swap i j)) (Equiv.swap i j) *
      weylRepresentative (F := F) B (Equiv.swap i j) =
        B.blockScalar F.Carrier (adjacentSquareSigns (F := F) B i j) := by
  apply Units.ext
  ext a b
  rw [weylRepresentative_adjacent_square_entry B hij, B.coe_blockScalar, Matrix.diagonal_apply]
  by_cases hab : a = b
  · subst b
    rw [ite_eq_left rfl, ite_eq_left rfl]
    change (-1 : F.Carrier) ^
        ((if blockIndex B a = i then B.size j else 0) +
          (if blockIndex B a = j then B.size i else 0)) =
      ((adjacentSquareSigns (F := F) B i j (blockIndex B a) : F.Carrierˣ) : F.Carrier)
    simp only [adjacentSquareSigns, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  · simp [hab]

end Langlands.NormalizedIntertwining
