import Langlands.Endoscopy.Real.RealEllipticElimination
import Langlands.Endoscopy.Real.RealEllipticCornerStatement

/-! # The spin action on the Lie algebra in paired coordinates -/

noncomputable section

namespace Langlands.Endoscopy.Real.EllipticClifford

open EvenOrthogonal hiding matrix
open EllipticFiltration EllipticKilling EllipticTriple EllipticPosition

variable {m : ℕ}

/-- Transposition for the bilinear pairing of opposite axes. -/
def pairedTranspose (M : Mat m) : Mat m := Matrix.of fun i j => M j.swap i.swap

theorem pairedTranspose_mul (A B : Mat m) :
    pairedTranspose (A * B) = pairedTranspose B * pairedTranspose A := by
  ext i j
  simp only [pairedTranspose, Matrix.of_apply, Matrix.mul_apply]
  refine Fintype.sum_equiv (Equiv.sumComm _ _) _ _ fun k => ?_
  change A j.swap k * B k i.swap = B k.swap.swap i.swap * A j.swap k.swap.swap
  simp [mul_comm]

theorem pairedTranspose_vector (g : Spin m) : pairedTranspose (vector m g) = vector m g⁻¹ := by
  ext i j
  exact (EllipticCorner.inverse_entry (isometry g)
    (show vector m g * vector m g⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one]) i j).symm

theorem pairedTranspose_matrix (X : algebra m) : pairedTranspose (matrix X) = -matrix X := by
  ext i j
  exact (neg_eq_iff_eq_neg.mpr (skew_entry X i j)).symm

/-- The conjugation action on the skew endomorphisms of the vector space. -/
def adjoint (g : Spin m) (X : algebra m) : algebra m :=
  ofMatrix (vector m g * matrix X * vector m g⁻¹) (by
    have h : pairedTranspose (vector m g * matrix X * vector m g⁻¹) =
        -(vector m g * matrix X * vector m g⁻¹) := by
      rw [pairedTranspose_mul, pairedTranspose_mul, pairedTranspose_vector,
        pairedTranspose_vector, inv_inv, pairedTranspose_matrix, neg_mul, mul_neg, mul_assoc]
    intro i j
    exact neg_eq_iff_eq_neg.mp (congrFun (congrFun h.symm i) j))

theorem matrix_adjoint (g : Spin m) (X : algebra m) :
    matrix (adjoint g X) = vector m g * matrix X * vector m g⁻¹ := matrix_ofMatrix _ _

scoped instance adjointAction : MulAction (Spin m) (algebra m) where
  smul := adjoint
  one_smul X := by
    apply matrix_injective
    change matrix (adjoint 1 X) = _
    rw [matrix_adjoint, inv_one, map_one, one_mul, mul_one]
  mul_smul g h X := by
    apply matrix_injective
    change matrix (adjoint (g * h) X) = matrix (adjoint g (adjoint h X))
    simp only [matrix_adjoint, mul_inv_rev, map_mul, mul_assoc]

theorem neg_grade_swap (i : Index m) : (-EllipticFiltration.grade) i.swap = -(-EllipticFiltration.grade) i := by
  simp only [Pi.neg_apply, grade_swap]

theorem realization (m : ℕ) : Realization (vector m) (radical EllipticFiltration.grade) (radical (-EllipticFiltration.grade)) matrix where
  faithful := matrix_injective
  equivariant := matrix_adjoint
  positive _ := radical_raises grade_swap
  negative _ := radical_raises neg_grade_swap
  detects := detects neg_grade_swap

/-- The pinned vector realization with both concrete opposite subgroups. -/
theorem vectorData (m : ℕ) [NeZero m] : EllipticVector.Data (vector m) (embed m) simple
    (radical EllipticFiltration.grade) (radical (-EllipticFiltration.grade)) matrix where
  lie := realization m
  torus := vectorTorus m
  pinning := pinning m
  injective := embed_injective m
  positive _ := radical_kernel grade_swap
  negative _ := radical_kernel neg_grade_swap

end Langlands.Endoscopy.Real.EllipticClifford
