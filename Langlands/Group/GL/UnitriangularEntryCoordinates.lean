import Langlands.Group.GL.UpperUnipotentEntryCoordinates
import Langlands.Group.GL.UpperUnipotentUnitPowers

/-! # Entry coordinates on upper unitriangular matrices over a commutative ring -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GeneralLinear

open BlockShape UpperUnipotentFactorization
open MeasureTheory

universe u

variable {R : Type u} [CommRing R] {r : ℕ}

private def strictEntryMatrix (X : UpperEntryPair r → R) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j => if h : i < j then X ⟨(i, j), h⟩ else 0

private theorem strictUpper_strictEntryMatrix (X : UpperEntryPair r → R) :
    StrictUpper (strictEntryMatrix X) := by
  intro i j h
  simp [strictEntryMatrix, h]

/-- Read the strictly upper entries of an upper unitriangular matrix over a commutative ring. -/
def unitriangularEntryEquiv : upperUnipotent r R ≃ (UpperEntryPair r → R) where
  toFun g ij := g.val.val ij.val.1 ij.val.2
  invFun X := upperUnipotentOfStrict (strictEntryMatrix X) (strictUpper_strictEntryMatrix X)
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    rw [upperUnipotentOfStrict_val]
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [strictEntryMatrix, hij, Matrix.one_apply_ne hij.ne]
    · simp [strictEntryMatrix]
    · simp [strictEntryMatrix, not_lt_of_gt hji, Matrix.one_apply_ne hji.ne', g.property.1 hji]
  right_inv X := by
    funext ij
    obtain ⟨⟨i, j⟩, hij⟩ := ij
    change i < j at hij
    simp [strictEntryMatrix, hij, Matrix.one_apply_ne hij.ne]

@[simp] theorem unitriangularEntryEquiv_apply (g : upperUnipotent r R) (ij : UpperEntryPair r) :
    unitriangularEntryEquiv g ij = g.val.val ij.val.1 ij.val.2 := rfl

@[simp] theorem unitriangularEntryEquiv_symm_apply_upper (X : UpperEntryPair r → R)
    {i j : Fin r} (h : i < j) : (unitriangularEntryEquiv.symm X).val.val i j = X ⟨(i, j), h⟩ :=
  congrFun (unitriangularEntryEquiv.apply_symm_apply X) ⟨(i, j), h⟩

/-- Multiplication in entry coordinates ordered by superdiagonal. -/
theorem unitriangularEntryEquiv_mul (g h : upperUnipotent r R) (ij : UpperEntryPair r) :
    unitriangularEntryEquiv (g * h) ij =
      unitriangularEntryEquiv g ij + unitriangularEntryEquiv h ij +
        ∑ k : {k : Fin r // ij.1.1 < k ∧ k < ij.1.2},
          unitriangularEntryEquiv g ⟨(ij.1.1, k), k.2.1⟩ *
            unitriangularEntryEquiv h ⟨(k, ij.1.2), k.2.2⟩ := by
  have hmul := (singletons r).radicalCoordinates_mul R
    (upperUnipotentEquivRadical R g) (upperUnipotentEquivRadical R h) ij.2
  rw [← map_mul] at hmul
  have h00 := congrFun (congrFun hmul 0) 0
  simpa only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Fin.sum_univ_one,
    radicalCoordinates_apply, singletons_index (n := r), upperUnipotentEquivRadical_apply_val,
    unitriangularEntryEquiv_apply] using h00

/-- The gap of a strictly upper entry. -/
def unitriangularEntryGap (ij : UpperEntryPair r) : ℕ := ij.val.2.val - ij.val.1.val

theorem unitriangularEntryGap_left (ij : UpperEntryPair r) {k : Fin r}
    (hik : ij.val.1 < k) (hkj : k < ij.val.2) :
    unitriangularEntryGap ⟨(ij.val.1, k), hik⟩ < unitriangularEntryGap ij := by
  have := show ij.val.1.val < k.val from hik
  have := show k.val < ij.val.2.val from hkj
  dsimp [unitriangularEntryGap]
  omega

theorem unitriangularEntryGap_right (ij : UpperEntryPair r) {k : Fin r}
    (hik : ij.val.1 < k) (hkj : k < ij.val.2) :
    unitriangularEntryGap ⟨(k, ij.val.2), hkj⟩ < unitriangularEntryGap ij := by
  have := show ij.val.1.val < k.val from hik
  have := show k.val < ij.val.2.val from hkj
  dsimp [unitriangularEntryGap]
  omega

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- The homeomorphism of the upper unitriangular group and its strict entries. -/
def unitriangularEntryHomeomorph : upperUnipotent r R ≃ₜ (UpperEntryPair r → R) where
  toEquiv := unitriangularEntryEquiv
  continuous_toFun := continuous_pi fun ij =>
    (Units.continuous_val.comp continuous_subtype_val).matrix_elem ij.1.1 ij.1.2
  continuous_invFun := by
    apply continuous_upperUnipotentOfStrict _ strictUpper_strictEntryMatrix
    refine continuous_matrix fun i j => ?_
    simp only [strictEntryMatrix, Matrix.of_apply]
    split_ifs with h
    · exact continuous_apply (⟨(i, j), h⟩ : UpperEntryPair r)
    · exact continuous_const

end Langlands.GeneralLinear
