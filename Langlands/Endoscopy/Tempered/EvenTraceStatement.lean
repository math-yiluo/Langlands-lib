import Langlands.Endoscopy.Tempered.TraceCartanStatement
import Langlands.Endoscopy.Classical.EvenOrthogonal

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal
open scoped _root_.Matrix
open Tempered

/-- Infinitesimal isometries for the form of Appendix A.3. -/
def lieSpace {F : Type} [Field F] (m : ℕ) (d : Fˣ) : Submodule F (Matrix (Index m) (Index m) F) where
  carrier := {X | Xᵀ * gram m d + gram m d * X = 0}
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
def lieTrace {F : Type} [Field F] (m : ℕ) (d : Fˣ) :
    LinearMap.BilinForm F (lieSpace m d) :=
  LinearMap.mk₂ F (fun X Y => Matrix.trace (X.val * Y.val))
    (by intros; simp [Matrix.add_mul]) (by intros; simp)
    (by intros; simp [Matrix.mul_add]) (by intros; simp)

/-- The trace form has the triangular realization for the rational binary plane. -/
def EvenTraceStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (m : ℕ) (d : Fˣ),
    TraceCartan.Realizes (lieTrace m d) (CartanLines.evenSO m d)

end Langlands.Endoscopy.EvenOrthogonal
