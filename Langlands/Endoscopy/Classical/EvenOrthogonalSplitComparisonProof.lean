import Langlands.Endoscopy.Classical.EvenOrthogonalSource

/-! # Split coordinates for the full even orthogonal group -/

namespace Langlands.Endoscopy.EvenOrthogonal

open GroupScheme.OrthogonalMatrix
open scoped _root_.Matrix

universe u

/-- Since `J` is its own inverse, reversing the factors in the inverse identity
exchanges the column and row conventions. -/
private theorem polar_reverse {l : Type} [Fintype l] [DecidableEq l]
    {F : Type*} [Field F] (A : Matrix (l ⊕ l) (l ⊕ l) F)
    (h : Aᵀ * polarMatrix l F * A = polarMatrix l F) :
    A * polarMatrix l F * Aᵀ = polarMatrix l F := by
  have hi : invMatrix A * A = 1 := by
    rw [invMatrix, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, h,
      polarMatrix_mul_self]
  have hr := mul_eq_one_comm.mp hi
  rw [invMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at hr
  simpa only [Matrix.mul_assoc, polarMatrix_mul_self, Matrix.mul_one, Matrix.one_mul]
    using congrArg (· * polarMatrix l F) hr

/-- In characteristic zero the polar equation also forces the quadratic defect
on every row to vanish. -/
private theorem column_iff_mem {l : Type} [Fintype l] [DecidableEq l]
    {F : Type*} [Field F] [CharZero F] (A : Matrix (l ⊕ l) (l ⊕ l) F) :
    Aᵀ * polarMatrix l F * A = polarMatrix l F ↔ A ∈ orthogonalGroup l F := by
  constructor
  · intro h
    have hs : defect A + (defect A)ᵀ = 0 := by
      rw [defect_add_transpose, polar_reverse A h, sub_self]
    refine (isAlt_iff _).2 ⟨hs, fun i => ?_⟩
    have hd := congrFun (congrFun hs i) i
    rw [Matrix.add_apply, Matrix.transpose_apply, Matrix.zero_apply] at hd
    exact add_self_eq_zero.mp hd
  · intro h
    apply polar_reverse Aᵀ
    rw [Matrix.transpose_transpose]
    exact ((mem_orthogonalGroup_iff' A).1 h).1

/-- Split coordinates identify the full groups and match their determinant-one subgroups. -/
theorem splitComparison : SplitComparisonStatement.{u} := by
  intro F _ _ m d r hr
  obtain ⟨_, _, _, hinj, hmul, hdet, _, himage⟩ := sourceStatement F m d F r hr
  have hmem (g : full m d) : sourceMatrix r g ∈ orthogonalGroup (Half m) F :=
    (column_iff_mem _).mp ((himage _).mp ⟨g, rfl⟩).1
  let f : full m d → orthogonalGroup (Half m) F := fun g => ⟨_, hmem g⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => hinj (congrArg Subtype.val h), ?_⟩
    intro A
    have hr0 : r ≠ 0 := by
      intro he
      exact d.ne_zero (hr.symm.trans (by simp [he]))
    obtain ⟨g, hg⟩ := (himage A.val).mpr ⟨(column_iff_mem _).mpr A.property, by
      intro σ
      have fixed (x : F) : σ x = x := σ.commutes x
      refine ⟨fun _ => Matrix.ext fun i j => fixed _, fun h => ?_⟩
      exact absurd ((fixed r).symm.trans h) (CharZero.eq_neg_self_iff.not.mpr hr0)⟩
    exact ⟨g, Subtype.ext hg⟩
  refine ⟨{ Equiv.ofBijective f hf with map_mul' := fun g h => Subtype.ext (hmul g h) },
    fun g => ⟨rfl, ?_⟩⟩
  change det m d g = 1 ↔ (sourceMatrix r g).det = 1
  rw [hdet]
  exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩

end Langlands.Endoscopy.EvenOrthogonal
