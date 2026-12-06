import Langlands.Algebra.RankOneMatrixParabolic
import Langlands.Representation.Archimedean.FiniteMatrixRepresentation
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Tensor coefficients for the rank-one Levi -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Langlands.Algebra.RankOneMatrix Langlands.Archimedean.BGChase
open scoped Matrix TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RankOneMatrixCoefficient

variable (r : ℕ)

local notation "D" => Fin (r + 2)
local notation "a" => (0 : D)
local notation "b" => Fin.last (r + 1)
local notation "Mat" => Matrix D D ℂ
local notation "Mid" => Matrix (Fin r) (Fin r) ℂ
local notation "Vec" => (D → ℂ)
local notation "mid" i => Fin.castSucc (Fin.succ i)

/-- Take the submatrix between the two Witt lines. -/
def middleSubmatrix (X : Mat) : Mid := X.submatrix (fun i => mid i) (fun i => mid i)

private theorem left_ne_right : a ≠ b :=
  Fin.castSucc_ne_last (0 : Fin (r + 1))

private theorem middle_ne_left (i : Fin r) : (mid i) ≠ a := by
  intro h
  have he := congrArg Fin.val h
  simp at he

private theorem middle_weight (i : Fin r) : weight a b (mid i) = 0 := by
  simp only [weight, ite_eq_right (middle_ne_left r i), ite_eq_right (Fin.castSucc_ne_last _)]

private theorem left_weight : weight a b a = 1 := weight_left _ _

private theorem right_weight : weight a b b = -1 := weight_right (left_ne_right r)

private def IsBlockDiagonal (X : Mat) : Prop :=
  ∀ i j, weight a b i ≠ weight a b j → X i j = 0

/-- The two scalars by which the line factors act on a coefficient quotient. -/
def lineScalar (w : ℂ × ℂ) (X : Mat) : ℂ := w.1 * X a a + w.2 * X b b

/-- A finite-dimensional ambient matrix representation with a quotient for
the rank-one parabolic, described in terms of the middle matrix action. -/
structure Model where
  ambient : FiniteMatrixRepresentation (r + 2)
  middle : FiniteMatrixRepresentation r
  project : ambient.Space →ₗ[ℂ] middle.Space
  surjective_project : Function.Surjective project
  lineWeight : ℂ × ℂ
  levi (X : Mat) (hX : ∀ i j, weight a b i ≠ weight a b j → X i j = 0)
    (v : ambient.Space) :
    project (ambient.lie X v) =
      middle.lie (middleSubmatrix r X) (project v) + lineScalar r lineWeight X • project v
  positive (X : Mat) (hX : X ∈ positive a b) (v : ambient.Space) :
    project (ambient.lie X v) = 0

private def alternating (o : D) : Vec ⊗[ℂ] Vec →ₗ[ℂ] (Fin r → ℂ) :=
  TensorProduct.lift <| LinearMap.mk₂ ℂ
    (fun v w i => v o * w (mid i) - w o * v (mid i))
    (by intros; ext; simp [Pi.add_apply, mul_add, add_mul]; ring)
    (by intros; ext; simp [Pi.smul_apply, smul_eq_mul]; ring)
    (by intros; ext; simp [Pi.add_apply, mul_add, add_mul]; ring)
    (by intros; ext; simp [Pi.smul_apply, smul_eq_mul]; ring)

private theorem alternating_tmul (o : D) (v w : Vec) (i : Fin r) :
    alternating r o (v ⊗ₜ[ℂ] w) i = v o * w (mid i) - w o * v (mid i) := rfl

private theorem surjective_alternating (o : D) (ho : ∀ i : Fin r, (mid i) ≠ o) :
    Function.Surjective (alternating r o) := by
  intro v
  let w : Vec := Fin.lastCases 0 (Fin.cases 0 v)
  refine ⟨Pi.single (M := fun _ : D => ℂ) o 1 ⊗ₜ[ℂ] w, funext fun i => ?_⟩
  simp only [alternating_tmul, Pi.single_eq_same, Pi.single_eq_of_ne (ho i), one_mul, mul_zero,
    sub_zero, w, Fin.lastCases_castSucc, Fin.cases_succ]

private theorem mulVec_line (X : Mat) (o : D)
    (hX : ∀ j, j ≠ o → X o j = 0) (v : Vec) :
    (X *ᵥ v) o = X o o * v o := by
  classical
  change ∑ j : D, X o j * v j = _
  apply Finset.sum_eq_single o (fun j _ hj => by rw [hX j hj, zero_mul])
  simp

private theorem mulVec_middle (X : Mat) (v : Vec) (i : Fin r) :
    (X *ᵥ v) (mid i) = X (mid i) a * v a +
      (middleSubmatrix r X *ᵥ (fun j => v (mid j))) i + X (mid i) b * v b := by
  change (∑ j : D, X (mid i) j * v j) = _
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (fun j : Fin (r + 1) =>
    X (mid i) j.castSucc * v j.castSucc)]
  rfl

private theorem alternating_action (X : Mat) (o : D)
    (hX : ∀ j, j ≠ o → X o j = 0)
    (hcol : ∀ (i : Fin r) (j : D), (j = a ∨ j = b) → j ≠ o → X (mid i) j = 0)
    (ho : o = a ∨ o = b) (v w : Vec) :
    alternating r o ((X *ᵥ v) ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] (X *ᵥ w)) =
      middleSubmatrix r X *ᵥ alternating r o (v ⊗ₜ[ℂ] w) +
        X o o • alternating r o (v ⊗ₜ[ℂ] w) := by
  ext i
  have hmid (u : Vec) :
      (X *ᵥ u) (mid i) = (middleSubmatrix r X *ᵥ (fun j => u (mid j))) i + X (mid i) o * u o := by
    rw [mulVec_middle]
    rcases ho with rfl | rfl
    · rw [hcol i b (Or.inr rfl) (left_ne_right r).symm, zero_mul, add_zero, add_comm]
    · rw [hcol i a (Or.inl rfl) (left_ne_right r), zero_mul, zero_add]
  have hlinear :
      (middleSubmatrix r X *ᵥ alternating r o (v ⊗ₜ[ℂ] w)) i =
        v o * (middleSubmatrix r X *ᵥ (fun j => w (mid j))) i -
          w o * (middleSubmatrix r X *ᵥ (fun j => v (mid j))) i := by
    simp only [Matrix.mulVec, dotProduct, alternating_tmul, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [map_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, alternating_tmul,
    mulVec_line r X o hX, hmid, hlinear]
  ring

private abbrev columnLie (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin n → ℂ) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toLieHom

private theorem alternating_tensorLie (X : Mat) (o : D)
    (hX : ∀ j, j ≠ o → X o j = 0)
    (hcol : ∀ (i : Fin r) (j : D), (j = a ∨ j = b) → j ≠ o → X (mid i) j = 0)
    (ho : o = a ∨ o = b) (v : Vec ⊗[ℂ] Vec) :
    alternating r o (tensorLie (columnLie (r + 2)) (columnLie (r + 2)) X v) =
      middleSubmatrix r X *ᵥ alternating r o v + X o o • alternating r o v := by
  induction v using TensorProduct.inductionOn with
  | tmul v w =>
    exact alternating_action r X o hX hcol ho v w
  | add v w hv hw =>
    simp only [map_add, hv, hw, Matrix.mulVec_add, smul_add]
    abel

private theorem IsBlockDiagonal.leftColumn (X : Mat) (hX : IsBlockDiagonal r X) (i : Fin r) :
    X (mid i) a = 0 :=
  hX _ _ (by rw [middle_weight, left_weight]; decide)

private theorem IsBlockDiagonal.rightRow (X : Mat) (hX : IsBlockDiagonal r X)
    (j : D) (hj : j ≠ b) : X b j = 0 := by
  apply hX
  rw [right_weight]
  have h : 0 ≤ weight a b j := zero_le_weight hj
  omega

private theorem IsBlockDiagonal.leftColumnOff (X : Mat) (hX : IsBlockDiagonal r X)
    (i : D) (hi : i ≠ a) : X i a = 0 := by
  apply hX
  rw [left_weight]
  have h : weight a b i ≤ 0 := weight_le_zero hi
  omega

private theorem positive_rightRow (X : Mat) (hX : X ∈ positive a b) (j : D) : X b j = 0 :=
  mem_positive.mp hX _ _ (by rw [right_weight]; exact neg_one_le_weight _ _ _)

private theorem positive_leftColumn (X : Mat) (hX : X ∈ positive a b) (i : D) : X i a = 0 :=
  mem_positive.mp hX _ _ (by rw [left_weight]; exact weight_le_one _ _ _)

private theorem positive_middleSubmatrix (X : Mat) (hX : X ∈ positive a b) :
    middleSubmatrix r X = 0 := by
  ext i j
  exact mem_positive.mp hX _ _ (by rw [middle_weight, middle_weight])

private theorem middleSubmatrix_negTranspose (X : Mat) :
    middleSubmatrix r (-Xᵀ) = -(middleSubmatrix r X)ᵀ := rfl

/-- The alternating quotient of two natural factors, with weight on the
last Witt line. -/
def natural : Model r where
  ambient := (FiniteMatrixRepresentation.natural (r + 2)).tensor (FiniteMatrixRepresentation.natural (r + 2))
  middle := FiniteMatrixRepresentation.natural r
  project := alternating r b
  surjective_project := surjective_alternating r b (fun i => Fin.castSucc_ne_last i.succ)
  lineWeight := (0, 1)
  levi X hX v := by
    change alternating r b (tensorLie (columnLie (r + 2)) (columnLie (r + 2)) X v) =
      middleSubmatrix r X *ᵥ alternating r b v + lineScalar r (0, 1) X • alternating r b v
    simp only [lineScalar, zero_mul, one_mul, zero_add]
    apply alternating_tensorLie r X b (IsBlockDiagonal.rightRow r X hX) _ (Or.inr rfl)
    rintro i j (rfl | rfl) hj
    · exact IsBlockDiagonal.leftColumn r X hX i
    · exact (hj rfl).elim
  positive X hX v := by
    change alternating r b (tensorLie (columnLie (r + 2)) (columnLie (r + 2)) X v) = 0
    have hc (i : Fin r) (j : D) (hj : j = a ∨ j = b) (hn : j ≠ b) : X (mid i) j = 0 := by
      rcases hj with rfl | rfl
      · exact positive_leftColumn r X hX _
      · exact (hn rfl).elim
    refine (alternating_tensorLie r X b (fun j _ => positive_rightRow r X hX j) hc (Or.inr rfl) v).trans ?_
    rw [positive_middleSubmatrix r X hX, positive_rightRow r X hX b, Matrix.zero_mulVec,
      zero_smul, add_zero]

/-- The alternating quotient of two dual factors, with opposite weight on
the first Witt line. -/
def contragredient : Model r where
  ambient := (FiniteMatrixRepresentation.contragredient (r + 2)).tensor
    (FiniteMatrixRepresentation.contragredient (r + 2))
  middle := FiniteMatrixRepresentation.contragredient r
  project := alternating r a
  surjective_project := surjective_alternating r a (middle_ne_left r)
  lineWeight := (-1, 0)
  levi X hX v := by
    change alternating r a (tensorLie (columnLie (r + 2)) (columnLie (r + 2)) (-Xᵀ) v) =
      (-(middleSubmatrix r X)ᵀ) *ᵥ alternating r a v + lineScalar r (-1, 0) X • alternating r a v
    have hc (i : Fin r) (j : D) (hj : j = a ∨ j = b) (hn : j ≠ a) :
        (-Xᵀ) (mid i) j = 0 := by
      rcases hj with rfl | rfl
      · exact (hn rfl).elim
      · rw [Matrix.neg_apply, Matrix.transpose_apply, IsBlockDiagonal.rightRow r X hX (mid i)
          (Fin.castSucc_ne_last _), neg_zero]
    refine (alternating_tensorLie r (-Xᵀ) a (fun j hj => by
      rw [Matrix.neg_apply, Matrix.transpose_apply, IsBlockDiagonal.leftColumnOff r X hX j hj,
        neg_zero]) hc (Or.inl rfl) v).trans ?_
    rw [middleSubmatrix_negTranspose]
    simp only [lineScalar, Matrix.neg_apply, Matrix.transpose_apply, neg_mul, one_mul, zero_mul,
      add_zero]
  positive X hX v := by
    change alternating r a (tensorLie (columnLie (r + 2)) (columnLie (r + 2)) (-Xᵀ) v) = 0
    have hc (i : Fin r) (j : D) (hj : j = a ∨ j = b) (hn : j ≠ a) :
        (-Xᵀ) (mid i) j = 0 := by
      rcases hj with rfl | rfl
      · exact (hn rfl).elim
      · rw [Matrix.neg_apply, Matrix.transpose_apply, positive_rightRow r X hX (mid i), neg_zero]
    refine (alternating_tensorLie r (-Xᵀ) a (fun j _ => by
      rw [Matrix.neg_apply, Matrix.transpose_apply, positive_leftColumn r X hX j, neg_zero])
      hc (Or.inl rfl) v).trans ?_
    rw [middleSubmatrix_negTranspose, positive_middleSubmatrix r X hX]
    simp [positive_leftColumn r X hX a]

/-- The trivial coefficient model. -/
def trivial : Model r where
  ambient := FiniteMatrixRepresentation.trivial (r + 2)
  middle := FiniteMatrixRepresentation.trivial r
  project := LinearMap.id
  surjective_project := Function.surjective_id
  lineWeight := (0, 0)
  levi X _ v := by
    change (0 : ℂ) = (0 : ℂ) + lineScalar r (0, 0) X • (show ℂ from v)
    simpa [lineScalar] using (zero_smul ℂ (show ℂ from v)).symm
  positive _ _ _ := rfl

/-- Tensor product of the coefficient models, adding the two line weights. -/
def tensor (A B : Model r) : Model r where
  ambient := A.ambient.tensor B.ambient
  middle := A.middle.tensor B.middle
  project := TensorProduct.map A.project B.project
  surjective_project := TensorProduct.map_surjective A.surjective_project B.surjective_project
  lineWeight := A.lineWeight + B.lineWeight
  levi X hX v := by
    change (TensorProduct.map A.project B.project) (tensorLie A.ambient.lie B.ambient.lie X v) =
      tensorLie A.middle.lie B.middle.lie (middleSubmatrix r X) ((TensorProduct.map A.project B.project) v) +
        lineScalar r (A.lineWeight + B.lineWeight) X • (TensorProduct.map A.project B.project) v
    induction v using TensorProduct.inductionOn with
    | tmul v w =>
      simp only [tensorLie_tmul, map_add, TensorProduct.map_tmul,
        A.levi X hX, B.levi X hX, TensorProduct.add_tmul, TensorProduct.tmul_add,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, lineScalar, Prod.fst_add, Prod.snd_add,
        add_mul, add_smul]
      abel
    | add v w hv hw => simp only [map_add, hv, hw, smul_add]; abel
  positive X hX v := by
    change (TensorProduct.map A.project B.project) (tensorLie A.ambient.lie B.ambient.lie X v) = 0
    induction v using TensorProduct.inductionOn with
    | tmul v w =>
      simp only [tensorLie_tmul, map_add, TensorProduct.map_tmul,
        A.positive X hX, B.positive X hX, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    | add v w hv hw => simp [map_add, hv, hw]

end RankOneMatrixCoefficient

end Langlands.Archimedean
