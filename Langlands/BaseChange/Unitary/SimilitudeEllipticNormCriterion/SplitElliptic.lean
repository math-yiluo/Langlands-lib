import Langlands.BaseChange.Unitary.SimilitudeEllipticNormCriterion.SplitNorm
import Langlands.BaseChange.RegularSemisimpleLevi
import Langlands.BaseChange.LeviNormDescent
import Langlands.BaseChange.Unitary.SimilitudeAdjointEntries
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Blocks
import Langlands.BaseChange.Unitary.SimilitudeNormPairConstantTerm.Radical
import Langlands.Group.GL.ReverseBlocks
import Langlands.Group.GL.TwoBlockShape

/-! # Elliptic split similitudes have a regular elliptic general linear component

Let `C` be a similitude model over a field `F` with split coordinates `P`, so that
`C.G ≅ GL_n(F) × Fˣ` (`P.groupEquiv`). For a block shape `B` of `n`, the standard Levi shape
`P.leviShape B` has shape `B` at the components selected by the idempotent of `P` and the
reversed shape at the others. A similitude whose general linear component lies in the Levi
subgroup of `B` lies in this standard Levi, and the standard Levi is proper when `B` has at
least two blocks. Hence a regular semisimple similitude that is elliptic (conjugate into no
proper standard Levi) has a regular elliptic general linear component: otherwise
`exists_twoBlock_of_regularSemisimple_of_not_regularElliptic` conjugates that component into a
two-block Levi. -/

noncomputable section

set_option autoImplicit false

open Langlands.GeneralLinear Langlands.JacquetLanglands Langlands.ProductLeviChamber

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel.SplitCoefficients

variable {F : Type*} [Field F] [TopologicalSpace F] {n : ℕ} {C : SimilitudeModel F n}
  (P : C.SplitCoefficients)

/-- The first split coordinate vanishes exactly on the annihilator of the idempotent. -/
theorem fst_eq_zero_iff (m : C.M) : (P.ringEquiv m).1 = 0 ↔ m * P.idempotent = 0 := by
  rw [← P.ringEquiv.map_eq_zero_iff, map_mul, ringEquiv_idempotent]
  constructor
  · intro h
    ext
    · simp [h]
    · simp
  · intro h
    simpa using congrArg Prod.fst h

theorem idempotent_mul_self : P.idempotent * P.idempotent = P.idempotent :=
  P.ringEquiv.injective (by rw [map_mul, ringEquiv_idempotent]; ext <;> simp)

theorem conj_idempotent :
    C.unitary.coefficientConjugation P.idempotent = 1 - P.idempotent :=
  P.ringEquiv.injective (by
    rw [P.conjugation_apply, ringEquiv_idempotent, map_sub, map_one, ringEquiv_idempotent]
    ext <;> simp)

/-- The components selected by the idempotent of the split coordinates. -/
def IsFirst (w : C.unitary.W) : Prop := P.idempotent w ≠ 0

theorem idempotent_apply_eq_one {w : C.unitary.W} (hw : P.IsFirst w) : P.idempotent w = 1 := by
  have h := congrFun P.idempotent_mul_self w
  change P.idempotent w * P.idempotent w = P.idempotent w at h
  have h' : P.idempotent w * (P.idempotent w - 1) = 0 := by rw [mul_sub, h, mul_one, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hw)

theorem isFirst_bar_iff (w : C.unitary.W) : P.IsFirst (C.unitary.bar w) ↔ ¬ P.IsFirst w := by
  have h := congrFun P.conj_idempotent w
  change C.unitary.c w (P.idempotent (C.unitary.bar w)) = 1 - P.idempotent w at h
  constructor
  · intro hb hw
    rw [P.idempotent_apply_eq_one hw, sub_self, map_eq_zero_iff _ (C.unitary.c w).injective] at h
    exact hb h
  · intro hw hb
    have h0 : P.idempotent w = 0 := not_not.mp hw
    rw [h0, sub_zero, hb, map_zero] at h
    exact zero_ne_one h

theorem eq_zero_of_isFirst {m : C.M} (h : (P.ringEquiv m).1 = 0) {w : C.unitary.W}
    (hw : P.IsFirst w) : m w = 0 := by
  have h' := congrFun ((P.fst_eq_zero_iff m).mp h) w
  change m w * P.idempotent w = 0 at h'
  exact (mul_eq_zero.mp h').resolve_right hw

theorem fst_eq_zero_of_forall {m : C.M} (h : ∀ w, P.IsFirst w → m w = 0) :
    (P.ringEquiv m).1 = 0 := by
  rw [fst_eq_zero_iff]
  funext w
  change m w * P.idempotent w = 0
  by_cases hw : P.IsFirst w
  · rw [h w hw, zero_mul]
  · rw [not_not.mp hw, mul_zero]

omit [TopologicalSpace F] in
theorem reverse_reverse' (B : BlockShape n) : B.reverse.reverse = B := by
  cases B with
  | mk length size positive sum_eq =>
    simp only [BlockShape.reverse, Fin.rev_rev]

open Classical in
/-- The standard Levi shape with shape `B` at the selected components. -/
def leviShape (B : BlockShape n) : StandardLeviShape C.unitary where
  blocks w := if P.IsFirst w then B else B.reverse
  reverseBlocks w := by
    by_cases hw : P.IsFirst w
    · have hb : ¬ P.IsFirst (C.unitary.bar w) := fun hb => (P.isFirst_bar_iff w).mp hb hw
      simp only [hw, hb, ite_true, ite_false]
    · have hb : P.IsFirst (C.unitary.bar w) := (P.isFirst_bar_iff w).mpr hw
      simp only [hw, hb, ite_true, ite_false]
      exact (reverse_reverse' B).symm


omit [TopologicalSpace F] in
/-- Entries of a general linear Levi element between different blocks vanish. -/
theorem entry_eq_zero_of_mem_leviSubgroup {B : BlockShape n} {g : Langlands.GeneralLinear n F}
    (hg : g ∈ B.leviSubgroup F) {i j : Fin n} (hij : B.coordinateBlock i ≠ B.coordinateBlock j) :
    (g : Matrix (Fin n) (Fin n) F) i j = 0 := by
  have h0 := (Langlands.BaseChange.mem_leviSubgroup_iff_offBlock_eq_zero B g).mp hg
  obtain ⟨⟨k, a⟩, rfl⟩ := B.indexEquiv.surjective i
  obtain ⟨⟨l, b⟩, rfl⟩ := B.indexEquiv.surjective j
  change g (B.index k a) (B.index l b) = 0
  apply h0 k l a b
  simpa only [BlockShape.coordinateBlock, Equiv.symm_apply_apply] using hij

/-- An entry of a similitude in terms of the adjoint entry of its inverse. -/
theorem matrixUnit_entry (y : C.G) (w : C.unitary.W) (i j : Fin n) :
    (C.matrixUnit y).val w i j =
      C.unitary.c w ((C.matrixUnit y⁻¹).val (C.unitary.bar w) j.rev i.rev) *
        C.scalar (C.multiplier y) w := by
  have h := C.matrixUnit_mul_adjoint y⁻¹
  have hy : (C.matrixUnit y).val = C.adjoint (C.matrixUnit y⁻¹).val *
      C.scalarMatrix (C.multiplier y) := by
    have e1 : (C.matrixUnit y).val * (C.matrixUnit y⁻¹).val = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    have e2 : C.scalarMatrix (C.multiplier y⁻¹) * C.scalarMatrix (C.multiplier y) = 1 := by
      rw [← map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, map_one]
    calc (C.matrixUnit y).val
        = (C.matrixUnit y).val * ((C.matrixUnit y⁻¹).val *
            C.adjoint (C.matrixUnit y⁻¹).val) * C.scalarMatrix (C.multiplier y) := by
          rw [h, mul_assoc, e2, mul_one]
      _ = C.adjoint (C.matrixUnit y⁻¹).val * C.scalarMatrix (C.multiplier y) := by
          rw [← mul_assoc, e1, one_mul]
  rw [hy]
  change (C.adjoint (C.matrixUnit y⁻¹).val w * C.scalarMatrix (C.multiplier y) w) i j = _
  rw [show C.scalarMatrix (C.multiplier y) w =
      Matrix.diagonal (fun _ => C.scalar (C.multiplier y) w) by
    ext a b
    rw [C.scalarMatrix_apply, Matrix.diagonal_apply], Matrix.mul_diagonal, C.adjoint_entry]

/-- A similitude whose general linear component lies in the Levi subgroup of `B` lies in the
standard Levi `P.leviShape B`. -/
theorem mem_standardLevi_leviShape {B : BlockShape n} {y : C.G}
    (hy : (P.groupEquiv y).1 ∈ B.leviSubgroup F) : y ∈ C.standardLevi (P.leviShape B) := by
  classical
  have hfirst (x : C.G) (hx : (P.groupEquiv x).1 ∈ B.leviSubgroup F) {w : C.unitary.W}
      (hw : P.IsFirst w) {i j : Fin n} (hij : B.coordinateBlock i ≠ B.coordinateBlock j) :
      (C.matrixUnit x).val w i j = 0 :=
    P.eq_zero_of_isFirst (m := fun w' => (C.matrixUnit x).val w' i j)
      (entry_eq_zero_of_mem_leviSubgroup hx hij) hw
  rw [C.mem_standardLevi_iff_offBlock_eq_zero]
  intro w i j hij
  by_cases hw : P.IsFirst w
  · have hb : (P.leviShape B).blocks w = B := by simp [leviShape, hw]
    rw [hb] at hij
    exact hfirst y hy hw hij
  · have hb : (P.leviShape B).blocks w = B.reverse := by simp [leviShape, hw]
    rw [hb] at hij
    have hbar : P.IsFirst (C.unitary.bar w) := (P.isFirst_bar_iff w).mpr hw
    have hinv : (P.groupEquiv y⁻¹).1 ∈ B.leviSubgroup F := by
      rw [map_inv]
      exact inv_mem hy
    have hij' : B.coordinateBlock j.rev ≠ B.coordinateBlock i.rev := by
      intro he
      apply hij
      apply Fin.ext
      have hi := B.val_coordinateBlock_reverse_rev i.rev
      have hj := B.val_coordinateBlock_reverse_rev j.rev
      rw [Fin.rev_rev] at hi hj
      rw [hi, hj, he]
    rw [matrixUnit_entry, hfirst y⁻¹ hinv hbar hij', map_zero, zero_mul]

/-- The standard Levi of a shape with at least two blocks is proper. -/
theorem standardLevi_leviShape_ne_top {B : BlockShape n} (hB : 1 < B.length) :
    C.standardLevi (P.leviShape B) ≠ ⊤ := by
  classical
  let k₀ : Fin B.length := ⟨0, by omega⟩
  let k₁ : Fin B.length := ⟨1, hB⟩
  let i₀ := B.index k₀ ⟨0, B.positive k₀⟩
  let j₀ := B.index k₁ ⟨0, B.positive k₁⟩
  have hblock (k : Fin B.length) (a : Fin (B.size k)) : B.coordinateBlock (B.index k a) = k := by
    change (B.indexEquiv.symm (B.indexEquiv ⟨k, a⟩)).1 = k
    rw [Equiv.symm_apply_apply]
  have hne : i₀ ≠ j₀ := by
    intro he
    have := congrArg B.coordinateBlock he
    rw [hblock, hblock] at this
    exact absurd (congrArg Fin.val this) (by simp [k₀, k₁])
  let u : Langlands.GeneralLinear n F := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (Matrix.transvection i₀ j₀ 1) (by rw [Matrix.det_transvection_of_ne _ _ hne]; exact one_ne_zero)
  intro htop
  have hz : P.groupEquiv.symm (u, 1) ∈ C.standardLevi (P.leviShape B) := by
    rw [htop]
    trivial
  rw [C.mem_standardLevi_iff_offBlock_eq_zero] at hz
  have hfst : (P.ringEquiv (fun w => (C.matrixUnit (P.groupEquiv.symm (u, 1))).val w i₀ j₀)).1 =
      0 := by
    refine P.fst_eq_zero_of_forall fun w hw => hz w i₀ j₀ ?_
    have hb : (P.leviShape B).blocks w = B := by simp [leviShape, hw]
    rw [hb, hblock, hblock]
    intro h
    exact absurd (congrArg Fin.val h) (by simp [k₀, k₁])
  have hu : ((P.groupEquiv (P.groupEquiv.symm (u, 1))).1 : Matrix (Fin n) (Fin n) F) i₀ j₀ = 0 :=
    hfst
  rw [P.groupEquiv.apply_symm_apply] at hu
  change Matrix.transvection i₀ j₀ (1 : F) i₀ j₀ = 0 at hu
  rw [Matrix.transvection, Matrix.add_apply, Matrix.one_apply_ne hne, zero_add,
    Matrix.single_apply_same] at hu
  exact one_ne_zero hu

/-- **An elliptic regular semisimple split similitude has a regular elliptic general linear
component.** -/
theorem isRegularElliptic_fst [NeZero n] {γ : C.G} (hreg : C.IsRegularSemisimple γ)
    (hell : C.IsElliptic γ) : IsRegularElliptic (P.groupEquiv γ).1 := by
  by_contra hne
  obtain ⟨k, hk, hkn, g, m, hconj, -⟩ :=
    exists_twoBlock_of_regularSemisimple_of_not_regularElliptic (NeZero.pos n) _
      (isRegularSemisimple_fst P hreg) hne
  let B := twoBlock n k hk hkn
  let x : C.G := P.groupEquiv.symm (g, 1)
  have hmem : MulAut.conj x⁻¹ γ ∈ C.standardLevi (P.leviShape B) := by
    apply P.mem_standardLevi_leviShape
    have hx : (P.groupEquiv x).1 = g := congrArg Prod.fst (P.groupEquiv.apply_symm_apply (g, 1))
    rw [MulAut.conj_apply, inv_inv, map_mul, map_mul, map_inv, Prod.fst_mul, Prod.fst_mul,
      Prod.fst_inv, hx, hconj]
    exact ⟨m, rfl⟩
  exact hell (P.leviShape B) (P.standardLevi_leviShape_ne_top (by simp [B, twoBlock])) x⁻¹ hmem

end SimilitudeModel.SplitCoefficients

end Langlands.BaseChange.Unitary
