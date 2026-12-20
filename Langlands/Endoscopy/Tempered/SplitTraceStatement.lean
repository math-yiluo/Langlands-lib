import Langlands.Endoscopy.Tempered.TraceCartanStatement
import Langlands.Endoscopy.Classical.SplitBC

noncomputable section

namespace Langlands.Endoscopy.SplitBC
open scoped _root_.Matrix
open Tempered

/-- Infinitesimal isometries for the form of Appendix A.3. -/
def lieSpace (b : Family) (n : ℕ) (F : Type) [Field F] : Submodule F (Mat b n F) where
  carrier := {X | Xᵀ * gram b n F + gram b n F * X = 0}
  zero_mem' := by simp
  add_mem' {X Y} hx hy := by
    change Xᵀ * _ + _ * X = 0 at hx
    change Yᵀ * _ + _ * Y = 0 at hy
    simp only [Set.mem_ofPred_eq, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    rw [add_add_add_comm, hx, hy, add_zero]
  smul_mem' c X hx := by
    change Xᵀ * _ + _ * X = 0 at hx
    simp only [Set.mem_ofPred_eq, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    rw [← smul_add, hx, smul_zero]

/-- Trace of the product on the infinitesimal isometries. -/
def lieTrace (b : Family) (n : ℕ) (F : Type) [Field F] :
    LinearMap.BilinForm F (lieSpace b n F) :=
  LinearMap.mk₂ F (fun X Y => Matrix.trace (X.val * Y.val))
    (by intros; simp [Matrix.add_mul]) (by intros; simp)
    (by intros; simp [Matrix.mul_add]) (by intros; simp)

/-- The trace form has the triangular realization giving `n` split toral lines. -/
def SplitTraceStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (b : Family) (n : ℕ),
    TraceCartan.Realizes (lieTrace b n F) (CartanLines.split n)

end Langlands.Endoscopy.SplitBC
