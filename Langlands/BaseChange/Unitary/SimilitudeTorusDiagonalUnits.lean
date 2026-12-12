import Langlands.BaseChange.Unitary.SimilitudeGroupTopology
import Langlands.BaseChange.Unitary.SimilitudeMultiplierImage

/-! # Diagonal units of the similitude torus -/

noncomputable section

set_option autoImplicit false

open Topology

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

private def diagonalUnit (x : C.T) (i : Fin n) : C.Mˣ := by
  let g := C.linearMatrix x.val
  have hd : Matrix.IsDiag g.val := (C.mem_T_iff x.val).mp x.property
  refine ⟨g.val i i, g.inv i i, ?_, ?_⟩
  · have h := congrArg (fun a : Matrix (Fin n) (Fin n) C.M => a i i) g.val_inv
    change (g.val * g.inv) i i = (1 : Matrix (Fin n) (Fin n) C.M) i i at h
    rwa [← hd.diagonal_diag, Matrix.diagonal_mul, Matrix.one_apply_eq] at h
  · have h := congrArg (fun a : Matrix (Fin n) (Fin n) C.M => a i i) g.inv_val
    change (g.inv * g.val) i i = (1 : Matrix (Fin n) (Fin n) C.M) i i at h
    rwa [← hd.diagonal_diag, Matrix.mul_diagonal, Matrix.one_apply_eq] at h

/-- Read the diagonal entries of the torus as coefficient units. -/
def torusDiagonal : C.T →* (Fin n → C.Mˣ) where
  toFun := C.diagonalUnit
  map_one' := funext fun i => Units.ext (by
    change (C.linearMatrix 1).val i i = 1
    rw [map_one, Units.val_one, Matrix.one_apply_eq])
  map_mul' x y := funext fun i => Units.ext (by
    have hd := (C.mem_T_iff x.val).mp x.property
    change (C.linearMatrix (x.val * y.val)).val i i =
      (C.linearMatrix x.val).val i i * (C.linearMatrix y.val).val i i
    rw [map_mul, Units.val_mul]
    nth_rw 1 [← hd.diagonal_diag]
    rw [Matrix.diagonal_mul]
    rfl)

theorem torusDiagonal_apply (x : C.T) (i : Fin n) :
    (C.torusDiagonal x i : C.M) = (C.linearMatrix x.val).val i i := rfl

theorem diagonalUnits_torusDiagonal (x : C.T) :
    C.diagonalUnits (C.torusDiagonal x) = C.matrixUnit x.val := by
  refine Units.ext (funext fun w => ?_)
  rw [C.diagonalUnits_apply]
  exact ((C.mem_T_iff_toPi x.val).mp x.property w).diagonal_diag

/-- The antidiagonal form pairs two opposite diagonal entries. -/
theorem torusDiagonal_mul_conj (x : C.T) (i : Fin n) :
    (C.torusDiagonal x i : C.M) *
      C.unitary.coefficientConjugation (C.torusDiagonal x i.rev : C.M) =
      C.scalar (C.multiplier x.val : S) := by
  have h := (C.adjoint.mem_similitudes_iff _).1 x.val.property
  funext w
  have he := congrArg (fun a : C.unitary.R => a w i i) h
  change ((C.matrixUnit x.val).val w * C.adjoint (C.matrixUnit x.val).val w) i i =
    C.scalarMatrix (C.multiplier x.val) w i i at he
  have hd : Matrix.IsDiag ((C.matrixUnit x.val).val w) :=
    (C.mem_T_iff_toPi x.val).mp x.property w
  nth_rw 1 [← hd.diagonal_diag] at he
  rw [Matrix.diagonal_mul, C.adjoint_entry, C.scalarMatrix_apply, ite_eq_left rfl] at he
  exact he

/-- Construct a torus element from units satisfying the diagonal similitude equations. -/
def ofTorusDiagonal (d : Fin n → C.Mˣ) (s : Sˣ)
    (h : ∀ i, (d i : C.M) * C.unitary.coefficientConjugation (d i.rev : C.M) = C.scalar (s : S)) :
    C.T := by
  let x : C.G := ⟨(C.diagonalUnits d, s), C.diagonalUnits_mem_similitudes s d h⟩
  refine ⟨x, (C.mem_T_iff_toPi x).mpr fun w => ?_⟩
  change Matrix.IsDiag ((C.diagonalUnits d : C.unitary.R) w)
  rw [C.diagonalUnits_apply]
  exact Matrix.isDiag_diagonal _

@[simp] theorem torusDiagonal_ofTorusDiagonal (d : Fin n → C.Mˣ) (s : Sˣ) (h) :
    C.torusDiagonal (C.ofTorusDiagonal d s h) = d := by
  funext i
  apply Units.ext
  funext w
  change (C.diagonalUnits d : C.unitary.R) w i i = (d i : C.M) w
  rw [C.diagonalUnits_apply, Matrix.diagonal_apply_eq]

@[simp] theorem multiplier_ofTorusDiagonal (d : Fin n → C.Mˣ) (s : Sˣ) (h) :
    C.multiplier (C.ofTorusDiagonal d s h).val = s := rfl

/-- The topology of the torus is induced by its tuple of diagonal units. -/
theorem isEmbedding_torusDiagonal [IsTopologicalRing S] [T2Space S] [NeZero n] :
    IsEmbedding C.torusDiagonal := by
  have hcont : Continuous C.torusDiagonal := by
    apply continuous_pi
    intro i
    apply Units.continuous_iff.mpr
    have hc : Continuous (fun x : C.T => C.linearMatrix x.val) :=
      C.continuous_linearMatrix.comp continuous_subtype_val
    have hv := (Units.continuous_val (M := Matrix (Fin n) (Fin n) C.M)).comp hc
    have hi := (Units.continuous_coe_inv (M := Matrix (Fin n) (Fin n) C.M)).comp hc
    exact ⟨(continuous_apply_apply i i).comp hv, (continuous_apply_apply i i).comp hi⟩
  have hd : Continuous C.diagonalUnits := by
    apply Units.continuous_iff.mpr
    have h : Continuous (fun d : Fin n → C.Mˣ => (C.diagonalUnits d : C.unitary.R)) := by
      apply continuous_pi
      intro w
      simp only [C.diagonalUnits_apply]
      exact (continuous_pi fun i => (continuous_apply w).comp
        (Units.continuous_val.comp (continuous_apply i))).matrix_diagonal
    exact ⟨h, by simpa only [Function.comp_def, map_inv] using h.comp continuous_inv⟩
  refine IsEmbedding.of_comp hcont hd ?_
  simpa only [Function.comp_def, C.diagonalUnits_torusDiagonal] using
    C.isClosedEmbedding_matrixUnit.isEmbedding.comp (IsEmbedding.subtypeVal (p := (· ∈ C.T)))

end Langlands.BaseChange.Unitary.SimilitudeModel
