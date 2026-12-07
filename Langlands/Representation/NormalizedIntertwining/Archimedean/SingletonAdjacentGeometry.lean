import Langlands.Group.GL.SingletonBlocks
import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Adjacent transpositions of singleton blocks

The standard integral of an adjacent transposition of singleton blocks
has one scalar coordinate. With the Tits representative used in
`Archimedean.Basic`, its matrix has the two-dimensional part
`[[0, -1], [1, z]]`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open BlockShape
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {i j : Fin n}

/-- Every shape whose blocks all have size one is the singleton shape. -/
theorem eq_singletons_of_size_one {B : BlockShape n} (h : ∀ a, B.size a = 1) :
    B = singletons n := by
  obtain ⟨len, size, pos, hsum⟩ := B
  have hsize : size = fun _ => 1 := funext h
  subst size
  have hlen : len = n := by simpa using hsum
  subst len
  rfl

/-- The only pair inverted by an adjacent transposition is the adjacent pair. -/
theorem adjacent_swap_inverts_iff (hij : (j : ℕ) = (i : ℕ) + 1) (a b : Fin n) :
    a < b ∧ Equiv.swap i j b < Equiv.swap i j a ↔ a = i ∧ b = j := by
  have hne : i ≠ j := by omega
  constructor
  · intro h
    by_cases hai : a = i <;> by_cases haj : a = j <;>
      by_cases hbi : b = i <;> by_cases hbj : b = j <;>
      simp [Equiv.swap_apply_def, hai, haj, hbi, hbj, hne, hne.symm] at h ⊢ <;> omega
  · rintro ⟨ha, hb⟩
    rw [ha, hb, Equiv.swap_apply_left, Equiv.swap_apply_right, and_self]
    omega

/-- The scalar coordinate of the standard integral for an adjacent singleton swap. -/
def adjacentSwapCoordinate (hij : (j : ℕ) = (i : ℕ) + 1) :
    InversionCoordinates (singletons n) (Equiv.swap i j) := by
  have hlt : i < j := by omega
  refine ⟨⟨⟨(i, j), hlt⟩, ?_⟩, (0 : Fin 1), (0 : Fin 1)⟩
  change (Equiv.swap i j).symm j < (Equiv.swap i j).symm i
  simpa using hlt

/-- The coordinate space of the adjacent singleton integral is a singleton. -/
@[instance_reducible]
def adjacentSwapCoordinatesUnique (hij : (j : ℕ) = (i : ℕ) + 1) :
    Unique (InversionCoordinates (singletons n) (Equiv.swap i j)) where
  default := adjacentSwapCoordinate hij
  uniq := by
    rintro ⟨⟨⟨⟨a, b⟩, hab⟩, hrev⟩, u, v⟩
    change (Equiv.swap i j).symm b < (Equiv.swap i j).symm a at hrev
    obtain ⟨ha, hb⟩ := (adjacent_swap_inverts_iff hij a b).mp ⟨hab, by simpa using hrev⟩
    subst a
    subst b
    have hu := Subsingleton.elim (α := Fin 1) u 0
    have hv := Subsingleton.elim (α := Fin 1) v 0
    cases hu
    cases hv
    rfl

private theorem singletons_blockPermutation (τ : Equiv.Perm (Fin n)) :
    (singletons n).blockPermutation τ = τ⁻¹ := by
  apply Equiv.ext
  intro a
  have h := (singletons n).blockPermutation_index τ (τ⁻¹ a) (0 : Fin 1)
  change (singletons n).blockPermutation τ ((singletons n).index (τ (τ⁻¹ a)) 0) =
    (singletons n).index (τ⁻¹ a) 0 at h
  rw [singletons_index, singletons_index, show τ (τ⁻¹ a) = a from τ.apply_symm_apply a] at h
  exact h

private theorem titsExponent_adjacent (hij : (j : ℕ) = (i : ℕ) + 1) (a : Fin n) :
    titsExponent (Equiv.swap i j) a = if a = i then 1 else 0 := by
  have h : (Finset.univ.filter fun b => a < b ∧ Equiv.swap i j b < Equiv.swap i j a) =
      if a = i then {j} else ∅ := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, adjacent_swap_inverts_iff hij]
    split_ifs with ha <;> simp [ha]
  rw [titsExponent, h]
  split_ifs <;> simp

variable (F : Type) [RCLike F]

/-- The two nontrivial diagonal entries of an adjacent rank-one factor. -/
def adjacentDiagonal (i j : Fin n) (a b : Fˣ) : Fin n → Fˣ :=
  fun k => if k = i then a else if k = j then b else 1

private theorem weylRepresentative_inv_adjacent (hij : (j : ℕ) = (i : ℕ) + 1) :
    (weylRepresentative F (singletons n) (Equiv.swap i j))⁻¹ =
      Iwasawa.diagonalUnits (adjacentDiagonal F i j (-1) 1) *
        permutation n F (Equiv.swap i j) := by
  have hs : titsSign F (Equiv.swap i j) =
      Iwasawa.diagonalUnits (adjacentDiagonal F i j (-1) 1) := by
    apply Units.ext
    change Matrix.diagonal (fun a => (-1 : F) ^ titsExponent (Equiv.swap i j) a) =
      Matrix.diagonal (fun a => (adjacentDiagonal F i j (-1) 1 a : F))
    congr 1
    funext a
    rw [titsExponent_adjacent hij]
    by_cases ha : a = i <;> simp [adjacentDiagonal, ha]
  have hinv : (titsSign F (Equiv.swap i j))⁻¹ = titsSign F (Equiv.swap i j) := rfl
  unfold weylRepresentative titsLift
  rw [singletons_blockPermutation, inv_inv, mul_inv_rev, permutation_inv, hinv, hs]
  simp

private theorem inversionRadical_adjacent (hij : (j : ℕ) = (i : ℕ) + 1)
    (x : InversionCoordinates (singletons n) (Equiv.swap i j) → F) :
    inversionRadical F (singletons n) (Equiv.swap i j) x =
      Matrix.GeneralLinearGroup.transvection i j (by omega) (x (adjacentSwapCoordinate hij)) := by
  let := adjacentSwapCoordinatesUnique hij
  let X : (singletons n).RadicalCoordinates F := fun ij a b =>
    if h : (Equiv.swap i j).symm ij.1.2 < (Equiv.swap i j).symm ij.1.1 then
      x ⟨⟨ij, h⟩, (a, b)⟩ else 0
  apply Units.ext
  ext a b
  change ((singletons n).radicalMatrix F X : Matrix (Fin n) (Fin n) F) a b =
    Matrix.transvection i j (x (adjacentSwapCoordinate hij)) a b
  by_cases hab : a < b
  · have h := (singletons n).radicalMatrix_apply_upper F X hab (0 : Fin 1) (0 : Fin 1)
    change ((singletons n).radicalMatrix F X : Matrix (Fin n) (Fin n) F)
      ((singletons n).index a 0) ((singletons n).index b 0) = _ at h
    rw [singletons_index, singletons_index] at h
    rw [h]
    change (if h : (Equiv.swap i j).symm b < (Equiv.swap i j).symm a then
      x ⟨⟨⟨(a, b), hab⟩, h⟩, (0 : Fin 1), (0 : Fin 1)⟩ else 0) = _
    have heq : (Equiv.swap i j).symm b < (Equiv.swap i j).symm a ↔ a = i ∧ b = j := by
      simpa [hab] using adjacent_swap_inverts_iff hij a b
    split
    · rename_i hrev
      obtain ⟨ha, hb⟩ := heq.mp hrev
      subst a
      subst b
      rw [show (⟨⟨⟨(i, j), hab⟩, hrev⟩, (0 : Fin 1), (0 : Fin 1)⟩ :
          InversionCoordinates (singletons n) (Equiv.swap i j)) = adjacentSwapCoordinate hij
        from Subsingleton.elim _ _]
      simp [Matrix.transvection, hab.ne]
    · rename_i hrev
      have hne : ¬ (i = a ∧ j = b) := fun h =>
        hrev (heq.mpr ⟨h.1.symm, h.2.symm⟩)
      simp [Matrix.transvection, hab.ne, hne]
  · by_cases he : a = b
    · subst b
      have h := (singletons n).radicalMatrix_apply_same F X a (0 : Fin 1) (0 : Fin 1)
      change ((singletons n).radicalMatrix F X : Matrix (Fin n) (Fin n) F)
        ((singletons n).index a 0) ((singletons n).index a 0) = 1 at h
      rw [singletons_index] at h
      rw [h]
      have hne : ¬ (i = a ∧ j = a) := by omega
      simp [Matrix.transvection, hne]
    · have hba : b < a := by omega
      have h := (singletons n).radicalMatrix_apply_lower F X hba (0 : Fin 1) (0 : Fin 1)
      change ((singletons n).radicalMatrix F X : Matrix (Fin n) (Fin n) F)
        ((singletons n).index a 0) ((singletons n).index b 0) = 0 at h
      rw [singletons_index, singletons_index] at h
      rw [h]
      have hne : ¬ (i = a ∧ j = b) := by omega
      simp [Matrix.transvection, hba.ne', hne]

/-- The signed rank-one chart in the rows of an adjacent singleton pair. -/
def adjacentSignedChart (i j : Fin n) (hij : i ≠ j) (z : F) : Langlands.GeneralLinear n F :=
  Iwasawa.diagonalUnits (adjacentDiagonal F i j (-1) 1) *
    (permutation n F (Equiv.swap i j) * Matrix.GeneralLinearGroup.transvection i j hij z)

/-- The Weyl lift and inversion coordinates give the signed rank-one chart. -/
theorem inv_weyl_mul_inversionRadical_adjacent (hij : (j : ℕ) = (i : ℕ) + 1)
    (x : InversionCoordinates (singletons n) (Equiv.swap i j) → F) :
    (weylRepresentative F (singletons n) (Equiv.swap i j))⁻¹ *
      inversionRadical F (singletons n) (Equiv.swap i j) x =
        adjacentSignedChart F i j (by omega) (x (adjacentSwapCoordinate hij)) := by
  rw [weylRepresentative_inv_adjacent F hij, inversionRadical_adjacent F hij,
    adjacentSignedChart, mul_assoc]

omit [RCLike F] in
/-- Evaluation at the unique coordinate preserves the product Haar measure. -/
theorem measurePreserving_adjacentSwapCoordinate [MeasurableSpace F]
    (hij : (j : ℕ) = (i : ℕ) + 1) (μ : Measure F) :
    MeasurePreserving (fun x : InversionCoordinates (singletons n) (Equiv.swap i j) → F =>
      x (adjacentSwapCoordinate hij)) (Measure.pi fun _ => μ) μ := by
  let := adjacentSwapCoordinatesUnique hij
  exact measurePreserving_piUnique (fun (_ : InversionCoordinates (singletons n)
    (Equiv.swap i j)) => μ)

/-- The entries of the signed chart in the two adjacent rows. -/
theorem adjacentSignedChart_apply (hij : i ≠ j) (z : F) (a b : Fin n) :
    (adjacentSignedChart F i j hij z : Matrix (Fin n) (Fin n) F) a b =
      if a = i then (if b = j then -1 else 0)
      else if a = j then (if b = i then 1 else if b = j then z else 0)
      else (1 : Matrix (Fin n) (Fin n) F) a b := by
  unfold adjacentSignedChart
  rw [Units.val_mul, Iwasawa.diagonalUnits_val, Matrix.diagonal_mul]
  change (adjacentDiagonal F i j (-1) 1 a : F) *
    (permutation n F (Equiv.swap i j) * Matrix.GeneralLinearGroup.transvection i j hij z) a b = _
  rw [permutation_mul_entry]
  change (adjacentDiagonal F i j (-1) 1 a : F) *
    Matrix.transvection i j z ((Equiv.swap i j)⁻¹ a) b = _
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hai : a = i
  · subst a
    by_cases hbj : b = j
    · subst b
      simp [adjacentDiagonal, hij]
    · simp [adjacentDiagonal, hbj, Ne.symm hbj, hij]
  · by_cases haj : a = j
    · subst a
      by_cases hbi : b = i
      · subst b
        simp [adjacentDiagonal, hij.symm]
      · by_cases hbj : b = j
        · subst b
          simp [adjacentDiagonal, hij, hij.symm]
        · simp [adjacentDiagonal, hbi, hbj, Ne.symm hbi, Ne.symm hbj, hij.symm]
    · simp [adjacentDiagonal, Equiv.swap_apply_def, hai, haj, Ne.symm hai]

/-- The signed chart factors into an upper transvection, two reciprocal diagonal
entries and a matrix with the specified two compact rows. -/
theorem adjacentSignedChart_factor (hij : i ≠ j) (z w : F) (r : Fˣ)
    (hr : (r : F) ^ 2 = 1 + w * z) (k : Langlands.GeneralLinear n F)
    (hi : ∀ b, k i b = if b = i then w / (r : F) else if b = j then -1 / (r : F) else 0)
    (hj : ∀ b, k j b = if b = i then 1 / (r : F) else if b = j then z / (r : F) else 0)
    (hout : ∀ a, a ≠ i → a ≠ j → ∀ b, k a b = (1 : Matrix (Fin n) (Fin n) F) a b) :
    adjacentSignedChart F i j hij z =
      Matrix.GeneralLinearGroup.transvection i j hij (-w / (r : F) ^ 2) *
        (Iwasawa.diagonalUnits (adjacentDiagonal F i j r⁻¹ r) * k) := by
  apply Units.ext
  ext a b
  rw [adjacentSignedChart_apply, Units.val_mul, Units.val_mul, Iwasawa.diagonalUnits_val]
  change _ = (Matrix.transvection i j (-w / (r : F) ^ 2) *
    (Matrix.diagonal (fun l => (adjacentDiagonal F i j r⁻¹ r l : F)) * k.val)) a b
  have hr₀ := Units.ne_zero r
  by_cases hai : a = i
  · subst a
    rw [Matrix.transvection_mul_apply_same, Matrix.diagonal_mul, Matrix.diagonal_mul, hi, hj]
    by_cases hbi : b = i
    · subst b
      simp [adjacentDiagonal, hij, hij.symm]
      field_simp
      ring
    · by_cases hbj : b = j
      · subst b
        simp [adjacentDiagonal, hij.symm]
        field_simp
        linear_combination -hr
      · simp [adjacentDiagonal, hij.symm, hbi, hbj]
  · rw [Matrix.transvection_mul_apply_of_ne i j a b hai, Matrix.diagonal_mul]
    by_cases haj : a = j
    · subst a
      rw [hj]
      by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp [adjacentDiagonal, hij.symm, hbi, hbj, hr₀]
      field_simp
    · rw [hout a hai haj b]
      simp [adjacentDiagonal, hai, haj]

/-- An upper transvection acts through the unipotent radical of the singleton shape. -/
theorem transvection_mem_singletons_unipotentSubgroup (hij : i < j) (c : F) :
    Matrix.GeneralLinearGroup.transvection i j hij.ne c ∈ (singletons n).unipotentSubgroup F := by
  rw [singletons_unipotentSubgroup]
  refine ⟨fun a b hba => ?_, fun a => ?_⟩
  · change b < a at hba
    change Matrix.transvection i j c a b = 0
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hba.ne',
      Matrix.single_apply_of_ne, add_zero]
    rintro ⟨rfl, rfl⟩
    exact lt_asymm hij hba
  · change Matrix.transvection i j c a a = 1
    rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.single_apply_of_ne, add_zero]
    rintro ⟨rfl, h⟩
    exact hij.ne h.symm

end Langlands.NormalizedIntertwining.Archimedean
