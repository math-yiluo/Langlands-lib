import Langlands.Group.GL.BlockShapeLabels
import Langlands.Group.GL.Maps
import Langlands.Representation.Jacquet.DiagonalIwahoriContraction
import Langlands.Representation.Aubert.GeneralLinearSpecialization
import Langlands.Endoscopy.GenericIntertwining.CellCriteria

/-! # Labelled block subgroups and fixed points of a twisted inverse transpose

Blocks of a general linear group given by integer labels of the coordinates, the
matrix description of the block subgroups through the labels, and the action on
them of transposition and of conjugation by matrices that send each label to its
negative.
-/

namespace Langlands.Endoscopy.SelfDualBlocks

open GeneralLinear GenericIntertwining.CellCriteria
open scoped Matrix

universe u

variable {N : ℕ}

/-! ### Matrix conditions given by labels -/

section Conditions

variable (lab : Fin N → ℤ) {R : Type u} [CommRing R]

/-- Vanishing strictly below the diagonal label blocks. -/
def IsUpper (X : Matrix (Fin N) (Fin N) R) : Prop := ∀ x y, lab y < lab x → X x y = 0

/-- Vanishing strictly above the diagonal label blocks. -/
def IsLower (X : Matrix (Fin N) (Fin N) R) : Prop := ∀ x y, lab x < lab y → X x y = 0

/-- Vanishing off the diagonal label blocks. -/
def IsBlockDiagonal (X : Matrix (Fin N) (Fin N) R) : Prop :=
  ∀ x y, lab x ≠ lab y → X x y = 0

/-- Identity diagonal label blocks. -/
def IsUnitDiagonal (X : Matrix (Fin N) (Fin N) R) : Prop :=
  ∀ x y, lab x = lab y → X x y = (1 : Matrix (Fin N) (Fin N) R) x y

/-- Nonzero entries only between coordinates with opposite labels. -/
def IsAntidiagonal (X : Matrix (Fin N) (Fin N) R) : Prop :=
  ∀ x y, X x y ≠ 0 → lab y = -lab x

variable {lab}

theorem isLower_transpose {X : Matrix (Fin N) (Fin N) R} (h : IsUpper lab X) :
    IsLower lab Xᵀ := fun x y hxy => h y x hxy

theorem isUpper_transpose {X : Matrix (Fin N) (Fin N) R} (h : IsLower lab X) :
    IsUpper lab Xᵀ := fun x y hxy => h y x hxy

theorem isBlockDiagonal_transpose {X : Matrix (Fin N) (Fin N) R} (h : IsBlockDiagonal lab X) :
    IsBlockDiagonal lab Xᵀ := fun x y hxy => h y x (Ne.symm hxy)

theorem isUnitDiagonal_transpose {X : Matrix (Fin N) (Fin N) R} (h : IsUnitDiagonal lab X) :
    IsUnitDiagonal lab Xᵀ := fun x y hxy => by
  rw [Matrix.transpose_apply, h y x hxy.symm, Matrix.one_apply, Matrix.one_apply]
  simp only [eq_comm]

/-- An entry of `A * X * B` with `A`, `B` antidiagonal only depends on the entries
of `X` at coordinates with the opposite labels. -/
theorem mul_mul_apply_congr {A B X Y : Matrix (Fin N) (Fin N) R} (hA : IsAntidiagonal lab A)
    (hB : IsAntidiagonal lab B) {x y : Fin N}
    (h : ∀ a b, lab a = -lab x → lab b = -lab y → X a b = Y a b) :
    (A * X * B) x y = (A * Y * B) x y := by
  simp only [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : A x a = 0
  · simp [ha]
  by_cases hb : B b y = 0
  · simp [hb]
  have ha' := hA x a ha
  have hb' := hB b y hb
  rw [h a b ha' (by omega)]

theorem isLower_mul_mul {A B X : Matrix (Fin N) (Fin N) R} (hA : IsAntidiagonal lab A)
    (hB : IsAntidiagonal lab B) (hX : IsUpper lab X) : IsLower lab (A * X * B) := by
  intro x y hxy
  rw [mul_mul_apply_congr (Y := 0) hA hB fun a b ha hb => hX a b (by omega)]
  simp

theorem isUpper_mul_mul {A B X : Matrix (Fin N) (Fin N) R} (hA : IsAntidiagonal lab A)
    (hB : IsAntidiagonal lab B) (hX : IsLower lab X) : IsUpper lab (A * X * B) := by
  intro x y hxy
  rw [mul_mul_apply_congr (Y := 0) hA hB fun a b ha hb => hX a b (by omega)]
  simp

theorem isBlockDiagonal_mul_mul {A B X : Matrix (Fin N) (Fin N) R} (hA : IsAntidiagonal lab A)
    (hB : IsAntidiagonal lab B) (hX : IsBlockDiagonal lab X) :
    IsBlockDiagonal lab (A * X * B) := by
  intro x y hxy
  rw [mul_mul_apply_congr (Y := 0) hA hB fun a b ha hb => hX a b (by omega)]
  simp

theorem isUnitDiagonal_mul_mul {A B X : Matrix (Fin N) (Fin N) R} (hA : IsAntidiagonal lab A)
    (hB : IsAntidiagonal lab B) (hAB : A * B = 1) (hX : IsUnitDiagonal lab X) :
    IsUnitDiagonal lab (A * X * B) := by
  intro x y hxy
  rw [mul_mul_apply_congr (Y := 1) hA hB fun a b ha hb => hX a b (by omega), Matrix.mul_one,
    hAB]

/-- Upper, lower and unit diagonal together force the identity. -/
theorem eq_one_of_isUpper_of_isLower {X : Matrix (Fin N) (Fin N) R} (hU : IsUpper lab X)
    (hL : IsLower lab X) (hD : IsUnitDiagonal lab X) : X = 1 := by
  ext x y
  rcases lt_trichotomy (lab x) (lab y) with h | h | h
  · rw [hL x y h, Matrix.one_apply_ne]
    rintro rfl
    exact lt_irrefl _ h
  · exact hD x y h
  · rw [hU x y h, Matrix.one_apply_ne]
    rintro rfl
    exact lt_irrefl _ h

/-- A unit diagonal matrix vanishing below the label blocks has determinant one. -/
theorem det_eq_one_of_isUpper {X : Matrix (Fin N) (Fin N) R} (hU : IsUpper lab X)
    (hD : IsUnitDiagonal lab X) : X.det = 1 := by
  have hX : X.BlockTriangular lab := fun x y h => hU x y h
  rw [hX.det]
  refine Finset.prod_eq_one fun a _ => ?_
  have : X.toSquareBlock lab a = 1 := by
    ext x y
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, hD x y (x.2.trans y.2.symm),
      Matrix.one_apply, Matrix.one_apply]
    simp only [Subtype.ext_iff]
  rw [this, Matrix.det_one]

theorem det_eq_one_of_isLower {X : Matrix (Fin N) (Fin N) R} (hL : IsLower lab X)
    (hD : IsUnitDiagonal lab X) : X.det = 1 := by
  rw [← Matrix.det_transpose]
  exact det_eq_one_of_isUpper (isUpper_transpose hL) (isUnitDiagonal_transpose hD)

end Conditions

/-! ### Block subgroups described by coordinates -/

section Coordinates

variable (B : BlockShape N) (R : Type u) [CommRing R]

theorem mem_parabolic_iff_coordinateBlock (g : GeneralLinear N R) :
    g ∈ B.parabolic R ↔ ∀ x y, B.coordinateBlock y < B.coordinateBlock x → g x y = 0 := by
  refine ⟨fun hg x y h => B.apply_eq_zero_of_mem_parabolic hg h, fun h => ?_⟩
  rw [B.mem_parabolic_iff]
  intro i j a b hji
  apply h
  rw [B.coordinateBlock_index_eq, B.coordinateBlock_index_eq]
  exact hji

theorem mem_oppositeParabolic_iff_coordinateBlock (g : GeneralLinear N R) :
    g ∈ B.oppositeParabolic R ↔
      ∀ x y, B.coordinateBlock x < B.coordinateBlock y → g x y = 0 := by
  refine ⟨fun hg x y h => B.apply_eq_zero_of_mem_oppositeParabolic hg h, fun h => ?_⟩
  rw [B.mem_oppositeParabolic_iff]
  intro i j a b hij
  apply h
  rw [B.coordinateBlock_index_eq, B.coordinateBlock_index_eq]
  exact hij

theorem mem_leviSubgroup_iff_coordinateBlock (g : GeneralLinear N R) :
    g ∈ B.leviSubgroup R ↔
      ∀ x y, B.coordinateBlock x ≠ B.coordinateBlock y → g x y = 0 :=
  ⟨fun hg _ _ h => B.apply_eq_zero_of_mem_leviSubgroup hg h,
    fun h => B.mem_leviSubgroup_of_apply_eq_zero h⟩

private theorem diagonal_blocks_iff (g : GeneralLinear N R) :
    (∀ (i : Fin B.length) (a b : Fin (B.size i)),
      g (B.index i a) (B.index i b) = if a = b then 1 else 0) ↔
    ∀ x y, B.coordinateBlock x = B.coordinateBlock y →
      g x y = (1 : Matrix (Fin N) (Fin N) R) x y := by
  constructor
  · intro h x y hxy
    obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
    obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
    have hij : i = j := by
      simpa only [BlockShape.coordinateBlock_indexEquiv] using hxy
    subst hij
    have h1 := h i a b
    change g (B.indexEquiv ⟨i, a⟩) (B.indexEquiv ⟨i, b⟩) = _ at h1
    rw [h1, Matrix.one_apply]
    congr 1
    exact propext ⟨fun hab => hab ▸ rfl, fun he => by
      have := B.indexEquiv.injective he
      exact eq_of_heq (Sigma.mk.inj_iff.mp this).2⟩
  · intro h i a b
    rw [h _ _ (by rw [B.coordinateBlock_index_eq, B.coordinateBlock_index_eq]),
      Matrix.one_apply]
    congr 1
    exact propext (B.index i).injective.eq_iff

theorem mem_unipotentSubgroup_iff_coordinateBlock (g : GeneralLinear N R) :
    g ∈ B.unipotentSubgroup R ↔
      (∀ x y, B.coordinateBlock y < B.coordinateBlock x → g x y = 0) ∧
        ∀ x y, B.coordinateBlock x = B.coordinateBlock y →
          g x y = (1 : Matrix (Fin N) (Fin N) R) x y := by
  rw [B.mem_unipotentSubgroup_iff, mem_parabolic_iff_coordinateBlock, diagonal_blocks_iff]

theorem mem_oppositeUnipotentSubgroup_iff_coordinateBlock (g : GeneralLinear N R) :
    g ∈ B.oppositeUnipotentSubgroup R ↔
      (∀ x y, B.coordinateBlock x < B.coordinateBlock y → g x y = 0) ∧
        ∀ x y, B.coordinateBlock x = B.coordinateBlock y →
          g x y = (1 : Matrix (Fin N) (Fin N) R) x y := by
  rw [B.mem_oppositeUnipotentSubgroup_iff, mem_oppositeParabolic_iff_coordinateBlock,
    diagonal_blocks_iff]

end Coordinates

/-! ### The block shape of monotone labels -/

section Labels

variable (lab : Fin N → ℤ)

/-- The block shape whose blocks are the level sets of `lab`. -/
abbrev shape : BlockShape N := BlockShape.ofLabels lab

variable {lab}

theorem coordinateBlock_eq_iff (hlab : Monotone lab) (x y : Fin N) :
    (shape lab).coordinateBlock x = (shape lab).coordinateBlock y ↔ lab x = lab y :=
  BlockShape.coordinateBlock_ofLabels_eq_iff lab
    (fun _ _ _ hxz hzy hxy => le_antisymm ((hlab hzy).trans hxy.symm.le) (hlab hxz)) x y

theorem coordinateBlock_mono (x y : Fin N) (h : x ≤ y) :
    (shape lab).coordinateBlock x ≤ (shape lab).coordinateBlock y := by
  rw [Fin.le_def, BlockShape.coordinateBlock_ofLabels, BlockShape.coordinateBlock_ofLabels]
  exact BlockShape.labelBreaks_mono lab h

theorem coordinateBlock_lt_iff (hlab : Monotone lab) (x y : Fin N) :
    (shape lab).coordinateBlock x < (shape lab).coordinateBlock y ↔ lab x < lab y := by
  constructor
  · intro h
    have hxy : x ≤ y := by
      by_contra hc
      exact absurd (coordinateBlock_mono y x (le_of_not_ge hc)) (not_le.mpr h)
    refine lt_of_le_of_ne (hlab hxy) fun he => h.ne ?_
    exact (coordinateBlock_eq_iff hlab x y).mpr he
  · intro h
    have hxy : x ≤ y := by
      by_contra hc
      exact absurd (hlab (le_of_not_ge hc)) (not_le.mpr h)
    refine lt_of_le_of_ne (coordinateBlock_mono x y hxy) fun he => h.ne ?_
    exact (coordinateBlock_eq_iff hlab x y).mp he

variable (R : Type u) [CommRing R]

theorem mem_parabolic_iff (hlab : Monotone lab) (g : GeneralLinear N R) :
    g ∈ (shape lab).parabolic R ↔ IsUpper lab (g : Matrix (Fin N) (Fin N) R) := by
  rw [mem_parabolic_iff_coordinateBlock]
  simp only [coordinateBlock_lt_iff hlab, IsUpper]

theorem mem_oppositeParabolic_iff (hlab : Monotone lab) (g : GeneralLinear N R) :
    g ∈ (shape lab).oppositeParabolic R ↔ IsLower lab (g : Matrix (Fin N) (Fin N) R) := by
  rw [mem_oppositeParabolic_iff_coordinateBlock]
  simp only [coordinateBlock_lt_iff hlab, IsLower]

theorem mem_leviSubgroup_iff (hlab : Monotone lab) (g : GeneralLinear N R) :
    g ∈ (shape lab).leviSubgroup R ↔
      IsBlockDiagonal lab (g : Matrix (Fin N) (Fin N) R) := by
  rw [mem_leviSubgroup_iff_coordinateBlock]
  simp only [ne_eq, coordinateBlock_eq_iff hlab, IsBlockDiagonal]

theorem mem_unipotentSubgroup_iff (hlab : Monotone lab) (g : GeneralLinear N R) :
    g ∈ (shape lab).unipotentSubgroup R ↔
      IsUpper lab (g : Matrix (Fin N) (Fin N) R) ∧
        IsUnitDiagonal lab (g : Matrix (Fin N) (Fin N) R) := by
  rw [mem_unipotentSubgroup_iff_coordinateBlock]
  simp only [coordinateBlock_lt_iff hlab, coordinateBlock_eq_iff hlab, IsUpper,
    IsUnitDiagonal]

theorem mem_oppositeUnipotentSubgroup_iff (hlab : Monotone lab) (g : GeneralLinear N R) :
    g ∈ (shape lab).oppositeUnipotentSubgroup R ↔
      IsLower lab (g : Matrix (Fin N) (Fin N) R) ∧
        IsUnitDiagonal lab (g : Matrix (Fin N) (Fin N) R) := by
  rw [mem_oppositeUnipotentSubgroup_iff_coordinateBlock]
  simp only [coordinateBlock_lt_iff hlab, coordinateBlock_eq_iff hlab, IsLower,
    IsUnitDiagonal]

theorem parabolic_inf_oppositeUnipotentSubgroup (hlab : Monotone lab) :
    (shape lab).parabolic R ⊓ (shape lab).oppositeUnipotentSubgroup R = ⊥ := by
  refine eq_bot_iff.mpr fun g hg => ?_
  obtain ⟨hP, hV⟩ := Subgroup.mem_inf.mp hg
  rw [mem_parabolic_iff R hlab] at hP
  rw [mem_oppositeUnipotentSubgroup_iff R hlab] at hV
  exact Subgroup.mem_bot.mpr (Units.ext (eq_one_of_isUpper_of_isLower hP hV.1 hV.2))

theorem leviSubgroup_inf_unipotentSubgroup' (hlab : Monotone lab) :
    (shape lab).leviSubgroup R ⊓ (shape lab).unipotentSubgroup R = ⊥ := by
  refine eq_bot_iff.mpr fun g hg => ?_
  obtain ⟨hM, hN⟩ := Subgroup.mem_inf.mp hg
  rw [mem_leviSubgroup_iff R hlab] at hM
  rw [mem_unipotentSubgroup_iff R hlab] at hN
  refine Subgroup.mem_bot.mpr (Units.ext (eq_one_of_isUpper_of_isLower hN.1 ?_ hN.2))
  intro x y hxy
  exact hM x y hxy.ne

theorem det_eq_one_of_mem_unipotentSubgroup (hlab : Monotone lab) {g : GeneralLinear N R}
    (hg : g ∈ (shape lab).unipotentSubgroup R) :
    (g : Matrix (Fin N) (Fin N) R).det = 1 := by
  rw [mem_unipotentSubgroup_iff R hlab] at hg
  exact det_eq_one_of_isUpper hg.1 hg.2

theorem det_eq_one_of_mem_oppositeUnipotentSubgroup (hlab : Monotone lab)
    {g : GeneralLinear N R} (hg : g ∈ (shape lab).oppositeUnipotentSubgroup R) :
    (g : Matrix (Fin N) (Fin N) R).det = 1 := by
  rw [mem_oppositeUnipotentSubgroup_iff R hlab] at hg
  exact det_eq_one_of_isLower hg.1 hg.2

end Labels

/-! ### Conjugation by label-reversing matrices and the twisted inverse transpose -/

section Twist

variable {lab : Fin N → ℤ} {R : Type u} [CommRing R]

/-- Both a matrix and its inverse send each label to its negative. -/
def IsReversing (lab : Fin N → ℤ) (w : GeneralLinear N R) : Prop :=
  IsAntidiagonal lab (w : Matrix (Fin N) (Fin N) R) ∧
    IsAntidiagonal lab ((w⁻¹ : GeneralLinear N R) : Matrix (Fin N) (Fin N) R)

theorem IsReversing.inv {w : GeneralLinear N R} (h : IsReversing lab w) :
    IsReversing lab w⁻¹ := ⟨h.2, by simpa only [inv_inv] using h.1⟩

variable (hlab : Monotone lab)
include hlab

theorem IsReversing.conj_mem_oppositeParabolic {w : GeneralLinear N R}
    (hw : IsReversing lab w) {g : GeneralLinear N R} (hg : g ∈ (shape lab).parabolic R) :
    w⁻¹ * g * w ∈ (shape lab).oppositeParabolic R := by
  rw [mem_parabolic_iff R hlab] at hg
  rw [mem_oppositeParabolic_iff R hlab]
  exact isLower_mul_mul hw.2 hw.1 hg

theorem IsReversing.conj_mem_parabolic {w : GeneralLinear N R}
    (hw : IsReversing lab w) {g : GeneralLinear N R}
    (hg : g ∈ (shape lab).oppositeParabolic R) :
    w⁻¹ * g * w ∈ (shape lab).parabolic R := by
  rw [mem_oppositeParabolic_iff R hlab] at hg
  rw [mem_parabolic_iff R hlab]
  exact isUpper_mul_mul hw.2 hw.1 hg

theorem IsReversing.conj_mem_leviSubgroup {w : GeneralLinear N R}
    (hw : IsReversing lab w) {g : GeneralLinear N R} (hg : g ∈ (shape lab).leviSubgroup R) :
    w⁻¹ * g * w ∈ (shape lab).leviSubgroup R := by
  rw [mem_leviSubgroup_iff R hlab] at hg ⊢
  exact isBlockDiagonal_mul_mul hw.2 hw.1 hg

theorem IsReversing.conj_mem_oppositeUnipotentSubgroup {w : GeneralLinear N R}
    (hw : IsReversing lab w) {g : GeneralLinear N R}
    (hg : g ∈ (shape lab).unipotentSubgroup R) :
    w⁻¹ * g * w ∈ (shape lab).oppositeUnipotentSubgroup R := by
  rw [mem_unipotentSubgroup_iff R hlab] at hg
  rw [mem_oppositeUnipotentSubgroup_iff R hlab]
  have h1 : ((w⁻¹ : GeneralLinear N R) : Matrix (Fin N) (Fin N) R) * (w : Matrix _ _ R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  exact ⟨isLower_mul_mul hw.2 hw.1 hg.1, isUnitDiagonal_mul_mul hw.2 hw.1 h1 hg.2⟩

theorem IsReversing.conj_mem_unipotentSubgroup {w : GeneralLinear N R}
    (hw : IsReversing lab w) {g : GeneralLinear N R}
    (hg : g ∈ (shape lab).oppositeUnipotentSubgroup R) :
    w⁻¹ * g * w ∈ (shape lab).unipotentSubgroup R := by
  rw [mem_oppositeUnipotentSubgroup_iff R hlab] at hg
  rw [mem_unipotentSubgroup_iff R hlab]
  have h1 : ((w⁻¹ : GeneralLinear N R) : Matrix (Fin N) (Fin N) R) * (w : Matrix _ _ R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  exact ⟨isUpper_mul_mul hw.2 hw.1 hg.1, isUnitDiagonal_mul_mul hw.2 hw.1 h1 hg.2⟩

/-- Conjugation by a label-reversing matrix exchanges the two block radicals. -/
theorem IsReversing.conj_mem_oppositeUnipotentSubgroup_iff {w : GeneralLinear N R}
    (hw : IsReversing lab w) (g : GeneralLinear N R) :
    w⁻¹ * g * w ∈ (shape lab).oppositeUnipotentSubgroup R ↔
      g ∈ (shape lab).unipotentSubgroup R := by
  refine ⟨fun h => ?_, hw.conj_mem_oppositeUnipotentSubgroup hlab⟩
  have := hw.inv.conj_mem_unipotentSubgroup hlab h
  have e : w⁻¹⁻¹ * (w⁻¹ * g * w) * w⁻¹ = g := by group
  rwa [e] at this

theorem inverseTranspose_mem_oppositeParabolic {g : GeneralLinear N R}
    (hg : g ∈ (shape lab).parabolic R) :
    inverseTranspose N R g ∈ (shape lab).oppositeParabolic R := by
  have hg' := (shape lab).parabolic R |>.inv_mem hg
  rw [mem_parabolic_iff R hlab] at hg'
  rw [mem_oppositeParabolic_iff R hlab, inverseTranspose_coe]
  exact isLower_transpose hg'

theorem inverseTranspose_mem_parabolic {g : GeneralLinear N R}
    (hg : g ∈ (shape lab).oppositeParabolic R) :
    inverseTranspose N R g ∈ (shape lab).parabolic R := by
  have hg' := (shape lab).oppositeParabolic R |>.inv_mem hg
  rw [mem_oppositeParabolic_iff R hlab] at hg'
  rw [mem_parabolic_iff R hlab, inverseTranspose_coe]
  exact isUpper_transpose hg'

theorem inverseTranspose_mem_leviSubgroup {g : GeneralLinear N R}
    (hg : g ∈ (shape lab).leviSubgroup R) :
    inverseTranspose N R g ∈ (shape lab).leviSubgroup R := by
  have hg' := (shape lab).leviSubgroup R |>.inv_mem hg
  rw [mem_leviSubgroup_iff R hlab] at hg' ⊢
  rw [inverseTranspose_coe]
  exact isBlockDiagonal_transpose hg'

theorem inverseTranspose_mem_oppositeUnipotentSubgroup {g : GeneralLinear N R}
    (hg : g ∈ (shape lab).unipotentSubgroup R) :
    inverseTranspose N R g ∈ (shape lab).oppositeUnipotentSubgroup R := by
  have hg' := (shape lab).unipotentSubgroup R |>.inv_mem hg
  rw [mem_unipotentSubgroup_iff R hlab] at hg'
  rw [mem_oppositeUnipotentSubgroup_iff R hlab, inverseTranspose_coe]
  exact ⟨isLower_transpose hg'.1, isUnitDiagonal_transpose hg'.2⟩

theorem inverseTranspose_mem_unipotentSubgroup {g : GeneralLinear N R}
    (hg : g ∈ (shape lab).oppositeUnipotentSubgroup R) :
    inverseTranspose N R g ∈ (shape lab).unipotentSubgroup R := by
  have hg' := (shape lab).oppositeUnipotentSubgroup R |>.inv_mem hg
  rw [mem_oppositeUnipotentSubgroup_iff R hlab] at hg'
  rw [mem_unipotentSubgroup_iff R hlab, inverseTranspose_coe]
  exact ⟨isUpper_transpose hg'.1, isUnitDiagonal_transpose hg'.2⟩

omit hlab in
/-- The inverse transpose twisted by conjugation with `J`:
`g ↦ J⁻¹ (gᵀ)⁻¹ J`. Its fixed points are the `g` with `gᵀ J g = J`. -/
def twist (J : GeneralLinear N R) : GeneralLinear N R →* GeneralLinear N R :=
  (MulAut.conj J⁻¹).toMonoidHom.comp (inverseTranspose N R).toMonoidHom

omit hlab in
theorem twist_apply (J g : GeneralLinear N R) :
    twist J g = J⁻¹ * inverseTranspose N R g * J := by
  simp [twist]

omit hlab in
/-- `g` is fixed by `twist J` exactly when it preserves the bilinear form of `J`. -/
theorem twist_eq_self_iff (J g : GeneralLinear N R) :
    twist J g = g ↔
      (g : Matrix (Fin N) (Fin N) R)ᵀ * (J : Matrix (Fin N) (Fin N) R) *
        (g : Matrix (Fin N) (Fin N) R) = J := by
  rw [twist_apply]
  constructor
  · intro h
    have h' : inverseTranspose N R g * J = J * g := by
      nth_rw 2 [← h]
      group
    have hv := congrArg Units.val h'
    simp only [Units.val_mul, inverseTranspose_coe] at hv
    calc (g : Matrix (Fin N) (Fin N) R)ᵀ * (J : Matrix _ _ R) * (g : Matrix _ _ R)
        = (g : Matrix (Fin N) (Fin N) R)ᵀ * ((J : Matrix _ _ R) * (g : Matrix _ _ R)) := by
          rw [Matrix.mul_assoc]
      _ = (g : Matrix (Fin N) (Fin N) R)ᵀ *
            ((((g⁻¹ : GeneralLinear N R) : Matrix _ _ R))ᵀ * (J : Matrix _ _ R)) := by
          rw [hv]
      _ = ((((g⁻¹ : GeneralLinear N R) : Matrix _ _ R)) * (g : Matrix _ _ R))ᵀ *
            (J : Matrix _ _ R) := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = J := by
          rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one,
            Matrix.one_mul]
  · intro h
    have h' : inverseTranspose N R g * J = J * g := by
      apply Units.ext
      simp only [Units.val_mul, inverseTranspose_coe]
      calc (((g⁻¹ : GeneralLinear N R) : Matrix (Fin N) (Fin N) R))ᵀ * (J : Matrix _ _ R)
          = (((g⁻¹ : GeneralLinear N R) : Matrix (Fin N) (Fin N) R))ᵀ *
              ((g : Matrix (Fin N) (Fin N) R)ᵀ * (J : Matrix _ _ R) *
                (g : Matrix (Fin N) (Fin N) R)) := by rw [h]
        _ = ((g : Matrix (Fin N) (Fin N) R) *
              ((g⁻¹ : GeneralLinear N R) : Matrix (Fin N) (Fin N) R))ᵀ *
              (J : Matrix _ _ R) * (g : Matrix (Fin N) (Fin N) R) := by
          rw [Matrix.transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
        _ = (J : Matrix _ _ R) * (g : Matrix (Fin N) (Fin N) R) := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one,
            Matrix.one_mul]
    rw [mul_assoc, h', ← mul_assoc, inv_mul_cancel, one_mul]

theorem twist_mem_parabolic {J : GeneralLinear N R} (hJ : IsReversing lab J)
    {g : GeneralLinear N R} (hg : g ∈ (shape lab).parabolic R) :
    twist J g ∈ (shape lab).parabolic R := by
  rw [twist_apply]
  exact hJ.conj_mem_parabolic hlab (inverseTranspose_mem_oppositeParabolic hlab hg)

theorem twist_mem_leviSubgroup {J : GeneralLinear N R} (hJ : IsReversing lab J)
    {g : GeneralLinear N R} (hg : g ∈ (shape lab).leviSubgroup R) :
    twist J g ∈ (shape lab).leviSubgroup R := by
  rw [twist_apply]
  exact hJ.conj_mem_leviSubgroup hlab (inverseTranspose_mem_leviSubgroup hlab hg)

theorem twist_mem_unipotentSubgroup {J : GeneralLinear N R} (hJ : IsReversing lab J)
    {g : GeneralLinear N R} (hg : g ∈ (shape lab).unipotentSubgroup R) :
    twist J g ∈ (shape lab).unipotentSubgroup R := by
  rw [twist_apply]
  exact hJ.conj_mem_unipotentSubgroup hlab
    (inverseTranspose_mem_oppositeUnipotentSubgroup hlab hg)

theorem twist_mem_oppositeUnipotentSubgroup {J : GeneralLinear N R} (hJ : IsReversing lab J)
    {g : GeneralLinear N R} (hg : g ∈ (shape lab).oppositeUnipotentSubgroup R) :
    twist J g ∈ (shape lab).oppositeUnipotentSubgroup R := by
  rw [twist_apply]
  exact hJ.conj_mem_oppositeUnipotentSubgroup hlab
    (inverseTranspose_mem_unipotentSubgroup hlab hg)

end Twist

/-! ### Fixed-point subgroups -/

section Fixed

variable {lab : Fin N → ℤ} {R : Type u} [CommRing R] {J : GeneralLinear N R}
  {G C : Subgroup (GeneralLinear N R)}

/-- The hypotheses on a subgroup `G` of `GL_N` cut out by a form `J` that reverses
the labels, possibly intersected with a subgroup `C` containing both block radicals. -/
structure IsFormGroup (lab : Fin N → ℤ) (J : GeneralLinear N R)
    (G C : Subgroup (GeneralLinear N R)) : Prop where
  monotone : Monotone lab
  reversing : IsReversing lab J
  mem_iff : ∀ g, g ∈ G ↔ twist J g = g ∧ g ∈ C
  unipotent_le : (shape lab).unipotentSubgroup R ≤ C
  opposite_le : (shape lab).oppositeUnipotentSubgroup R ≤ C

theorem IsFormGroup.factorClosed_levi (h : IsFormGroup lab J G C) :
    FactorClosed G ((shape lab).leviSubgroup R) ((shape lab).unipotentSubgroup R) :=
  factorClosed_of_fixed (twist J) C h.mem_iff
    (fun _ ha => twist_mem_leviSubgroup h.monotone h.reversing ha)
    (fun _ hb => twist_mem_unipotentSubgroup h.monotone h.reversing hb)
    (leviSubgroup_inf_unipotentSubgroup' R h.monotone) h.unipotent_le

theorem IsFormGroup.factorClosed_cell (h : IsFormGroup lab J G C) :
    FactorClosed G ((shape lab).parabolic R) ((shape lab).oppositeUnipotentSubgroup R) :=
  factorClosed_of_fixed (twist J) C h.mem_iff
    (fun _ ha => twist_mem_parabolic h.monotone h.reversing ha)
    (fun _ hb => twist_mem_oppositeUnipotentSubgroup h.monotone h.reversing hb)
    (parabolic_inf_oppositeUnipotentSubgroup R h.monotone) h.opposite_le

/-- The block subgroups of `GL_N` restrict to a semidirect decomposition of the
parabolic subgroup of `G`. -/
theorem IsFormGroup.semidirect (h : IsFormGroup lab J G C) :
    Aubert.General.IsSemidirectDecomposition
      (((shape lab).parabolic R).comap G.subtype) (((shape lab).leviSubgroup R).comap G.subtype)
      (((shape lab).unipotentSubgroup R).comap G.subtype) :=
  semidirect_comap (shape lab).generalSemidirectDecomposition h.factorClosed_levi

end Fixed

end Langlands.Endoscopy.SelfDualBlocks
