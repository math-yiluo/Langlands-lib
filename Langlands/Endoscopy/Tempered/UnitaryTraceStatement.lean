import Langlands.Endoscopy.Tempered.UnitaryRegularStatement
import Langlands.Endoscopy.Tempered.TraceCartanStatement
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension

noncomputable section
namespace Langlands.Endoscopy.UnitaryRegular
open Tempered Tempered.TraceCartan
open scoped _root_.Matrix

variable {F : Type} [Field F]

/-- The nonidentity automorphism of the quadratic algebra. -/
def conjugation (a : Fˣ) : Extension a ≃ₐ[F] Extension a where
  __ := starRingAut
  commutes' x := by
    change star (algebraMap F (Extension a) x) = _
    ext <;> simp

/-- The rational unitary Lie algebra for the signed antidiagonal. -/
def lieSpace (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ) :
    Submodule F (Matrix (Fin n) (Fin n) (Extension a)) where
  carrier := {X | InLie (conjugation a) X}
  zero_mem' := by simp [InLie]
  add_mem' {X Y} hx hy := by
    have he : (X + Y).map (conjugation a) = X.map (conjugation a) + Y.map (conjugation a) := by
      ext i j : 1
      simp
    simp only [Set.mem_ofPred_eq, InLie, he, Matrix.transpose_add,
      Matrix.add_mul, Matrix.mul_add] at hx hy ⊢
    rw [add_add_add_comm, hx, hy, add_zero]
  smul_mem' c X hx := by
    have he : (c • X).map (conjugation a) = c • X.map (conjugation a) := by
      ext i j : 1
      simp
    simp only [Set.mem_ofPred_eq, InLie, he, Matrix.transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul] at hx ⊢
    rw [← smul_add, hx, smul_zero]

/-- The half-trace form of Appendix D.5. -/
def lieTrace (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ) :
    LinearMap.BilinForm F (lieSpace a n) :=
  LinearMap.mk₂ F (fun X Y => Algebra.trace F (Extension a) (Matrix.trace (X.val * Y.val)) / 2)
    (by intros; simp [Matrix.add_mul, add_div]) (by intros; simp [mul_div_assoc])
    (by intros; simp [Matrix.mul_add, add_div]) (by intros; simp [mul_div_assoc])

/-- Triangular decomposition and toral trace pairing for the quasi-split unitary group. -/
def UnitaryTraceStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
    conjugation a ≠ 1 ∧ Realizes (lieTrace a n) (CartanLines.unitary n a)

end Langlands.Endoscopy.UnitaryRegular
