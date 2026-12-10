import Langlands.Representation.NormalizedIntertwining.Archimedean.TwoBlockRowCovariance

/-!
# Rectangular tests in two-block open cell coordinates

The lower rows of the two-block open cell are `[I, X]` in exchanged column
coordinates. After a change of row basis, the rectangular variables are the
two pieces `[A, AX]`.
-/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.GodementJacquet
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell

variable {K : Type} [RCLike K] {r t : ℕ}

local notation "G" => Langlands.GeneralLinear (r + t + 2) K
local notation "A₀" => Matrix (Fin (t + 1)) (Fin (t + 1)) K
local notation "X₀" => Matrix (Fin (t + 1)) (Fin (r + 1)) K
local notation "Rows" => Matrix (Fin (t + 1)) (Fin ((r + 1) + (t + 1))) K
local notation "e" => GeneralLinear.reindex (R := K) (twoBlockRowIndex r t)

private def openCellColumns (r t : ℕ) :
    Fin (t + 1) ⊕ Fin (r + 1) ≃ Fin ((r + 1) + (t + 1)) :=
  (swapBlockEquiv r t).trans (twoBlockRowIndex r t)

private def joinOpenCellRows (p : A₀ × X₀) : Rows :=
  Matrix.of fun i j => Sum.elim (p.1 i) (p.2 i) ((openCellColumns r t).symm j)

private def splitOpenCellRows (Y : Rows) : A₀ × X₀ :=
  (Y.submatrix id (openCellColumns r t ∘ Sum.inl),
    Y.submatrix id (openCellColumns r t ∘ Sum.inr))

omit [RCLike K] in
private theorem splitOpenCellRows_join (p : A₀ × X₀) :
    splitOpenCellRows (joinOpenCellRows p) = p := by
  apply Prod.ext <;> ext i j <;> simp [splitOpenCellRows, joinOpenCellRows]

private theorem joinOpenCellRows_left_mul (A : A₀) (X : X₀) :
    joinOpenCellRows (A, A * X) = A * joinOpenCellRows (1, X) := by
  ext i j
  obtain ⟨j, rfl⟩ := (openCellColumns r t).surjective j
  cases j with
  | inl j =>
    simp only [joinOpenCellRows, Matrix.of_apply, Equiv.symm_apply_apply, Sum.elim_inl,
      Matrix.mul_apply]
    rw [← Matrix.mul_apply, Matrix.mul_one]
  | inr j =>
    simp only [joinOpenCellRows, Matrix.of_apply, Equiv.symm_apply_apply, Sum.elim_inr,
      Matrix.mul_apply]

private theorem twoBlockRowProjection_mul (g h : G) :
    twoBlockRowProjection (g * h) = twoBlockRowProjection g * (e h).val := by
  rw [twoBlockRowProjection, map_mul, Units.val_mul, trailingBlockRows_mul]
  rfl

private theorem twoBlockRowProjection_openCell (X : X₀) :
    twoBlockRowProjection (openCellWeyl K r t * openCellUnipotent K r t X) =
      joinOpenCellRows (1, X) := by
  ext i j
  obtain ⟨j, rfl⟩ := (openCellColumns r t).surjective j
  have h := congrArg (fun M => M (Sum.inr i) j) (openCell_submatrix X)
  change (openCellWeyl K r t * openCellUnipotent K r t X).val
    (blockEquiv r t (Sum.inr i)) (swapBlockEquiv r t j) =
    Matrix.fromBlocks (0 : Matrix (Fin (r + 1)) (Fin (t + 1)) K) 1 1 X (Sum.inr i) j at h
  change (openCellWeyl K r t * openCellUnipotent K r t X).val
    ((twoBlockRowIndex r t).symm (Fin.natAdd (r + 1) i))
    ((twoBlockRowIndex r t).symm (openCellColumns r t j)) = _
  rw [show (twoBlockRowIndex r t).symm (Fin.natAdd (r + 1) i) =
    blockEquiv r t (Sum.inr i) by rfl]
  rw [show (twoBlockRowIndex r t).symm (openCellColumns r t j) =
    swapBlockEquiv r t j from (twoBlockRowIndex r t).symm_apply_apply _]
  cases j <;> simpa [joinOpenCellRows] using h

open scoped Matrix.Norms.Operator in
private abbrev SmoothOpenCellTest (Ψ : ℂ × (A₀ × X₀) → ℂ) : Prop :=
  ContDiff ℝ ∞ Ψ

variable (K r t) in
/-- The change from row frames to the two rectangular test variables preserves
joint smoothness, parameter holomorphy and common compact support. -/
def TwoBlockOpenCellTestFor : Prop :=
  ∀ (g : G) (Φ : ℂ × Rows → ℂ), ContDiff ℝ ∞ Φ →
    (∀ Y, Differentiable ℂ (fun u => Φ (u, Y))) →
    (∃ S : Set Rows, IsCompact S ∧ ∀ u Y, Y ∉ S → Φ (u, Y) = 0) →
    ∃ Ψ : ℂ × (A₀ × X₀) → ℂ, SmoothOpenCellTest Ψ ∧
      (∀ A Y, Differentiable ℂ (fun u => Ψ (u, A, Y))) ∧
      (∃ T : Set (A₀ × X₀), IsCompact T ∧ ∀ u p, p ∉ T → Ψ (u, p) = 0) ∧
      ∀ u (A : A₀) (X : X₀), Ψ (u, A, A * X) =
        Φ (u, A * twoBlockRowProjection (openCellWeyl K r t * openCellUnipotent K r t X * g))

set_option maxHeartbeats 800000 in
variable (r t) in
theorem twoBlockOpenCellTest : TwoBlockOpenCellTestFor K r t := by
  intro g Φ hΦ hh ⟨S, hSc, hS⟩
  let L : (A₀ × X₀) →ₗ[ℝ] Rows := {
    toFun := fun p => joinOpenCellRows p * (e g).val
    map_add' := fun p q => by
      rw [show joinOpenCellRows (p + q) = joinOpenCellRows p + joinOpenCellRows q by
        ext i j
        simp only [joinOpenCellRows, Matrix.of_apply, Matrix.add_apply]
        cases (openCellColumns r t).symm j <;> rfl, Matrix.add_mul]
    map_smul' := fun c p => by
      rw [show joinOpenCellRows (c • p) = c • joinOpenCellRows p by
        ext i j
        simp only [joinOpenCellRows, Matrix.of_apply, Matrix.smul_apply]
        cases (openCellColumns r t).symm j <;> rfl, Matrix.smul_mul, RingHom.id_apply]
    }
  have hJoin : Continuous (joinOpenCellRows : A₀ × X₀ → Rows) := by
    apply continuous_matrix fun i j => ?_
    simp only [joinOpenCellRows, Matrix.of_apply]
    cases (openCellColumns r t).symm j with
    | inl k => exact continuous_fst.matrix_elem i k
    | inr k => exact continuous_snd.matrix_elem i k
  have hL : Continuous L := hJoin.matrix_mul continuous_const
  let M (Y : Rows) := splitOpenCellRows (Y * (e g⁻¹).val)
  have hM : Continuous M :=
    ((continuous_id.matrix_submatrix _ _).prodMk (continuous_id.matrix_submatrix _ _)).comp
      (continuous_id.matrix_mul continuous_const)
  have hML (p : A₀ × X₀) : M (L p) = p := by
    change splitOpenCellRows (joinOpenCellRows p * (e g).val * (e g⁻¹).val) = p
    rw [Matrix.mul_assoc, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one,
      Matrix.mul_one, splitOpenCellRows_join]
  let Ψ (q : ℂ × (A₀ × X₀)) := Φ (q.1, L q.2)
  refine ⟨Ψ, ?_, fun A Y => hh (L (A, Y)), ⟨M '' S, hSc.image hM, ?_⟩, ?_⟩
  · let _ : NormedAddCommGroup A₀ := Matrix.linftyOpNormedAddCommGroup
    let _ : SeminormedAddCommGroup A₀ := Matrix.linftyOpSeminormedAddCommGroup
    let _ : NormedSpace ℝ A₀ := Matrix.linftyOpNormedSpace
    let _ : NormedAddCommGroup X₀ := Matrix.linftyOpNormedAddCommGroup
    let _ : SeminormedAddCommGroup X₀ := Matrix.linftyOpSeminormedAddCommGroup
    let _ : NormedSpace ℝ X₀ := Matrix.linftyOpNormedSpace
    let Lc : (A₀ × X₀) →L[ℝ] Rows := ⟨L, hL⟩
    have harg : ContDiff ℝ ∞ (fun q : ℂ × (A₀ × X₀) => (q.1, Lc q.2)) :=
      contDiff_fst.prodMk (Lc.contDiff.comp contDiff_snd)
    exact hΦ.comp harg
  · exact fun u p hp => hS u (L p) (fun h => hp ⟨L p, h, hML p⟩)
  · intro u A X
    change Φ (u, joinOpenCellRows (A, A * X) * (e g).val) = _
    rw [joinOpenCellRows_left_mul, Matrix.mul_assoc, twoBlockRowProjection_mul,
      twoBlockRowProjection_openCell]

end Langlands.NormalizedIntertwining.Archimedean
