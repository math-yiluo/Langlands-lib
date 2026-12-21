import Langlands.Stabilization.Coefficient.SimpleTwist
import Langlands.Shimura.Unitary.KottwitzDualGroup

/-! # The orthogonal datum for the twist of GL₂ -/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Parameter Endoscopy.Data Shimura.KottwitzDual Matrix

namespace TwistedTwo

/-- The diagonal matrices of the complex special orthogonal group of the antidiagonal. -/
def diag (z : ℂˣ) : Matrix (Fin 2) (Fin 2) ℂ := !![↑z, 0; 0, ↑(z⁻¹)]

theorem diag_mul (s t : ℂˣ) : diag s * diag t = diag (s*t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem diag_one : diag 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diag]

/-- Identity component of the orthogonal centralizer, in ordinary GL₂ coordinates. -/
def torus : ℂˣ →* ComplexGL 2 where
  toFun z := ⟨diag z, diag z⁻¹, by rw [diag_mul, mul_inv_cancel, diag_one],
    by rw [diag_mul, inv_mul_cancel, diag_one]⟩
  map_one' := Units.ext diag_one
  map_mul' s t := Units.ext (diag_mul s t).symm

/-- The element interchanging the two middle coordinates in Arthur §1.2. -/
def reflection : ComplexGL 2 :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The orthogonal twisting element relative to the pinned involution, $J^{-1}\widetilde J$. -/
def sign : ComplexGL 2 :=
  ⟨!![-1, 0; 0, 1], !![-1, 0; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

open scoped Classical in
/-- The extension has diagonal fibre over `U`, and the reflection coset otherwise. -/
def Represents {W : Type*} [Group W] [TopologicalSpace W] (U : Subgroup W)
    (R : SimpleTwist W 2) (D : EndoscopicDatum R.L 1) : Prop :=
  D.s = Doubling.graph R.θ sign * Doubling.swap 2 ∧ D.cocycle = 1 ∧
  ∀ g w, (g, w) ∈ D.group ↔
    ∃ z : ℂˣ, Doubling.graph R.θ (torus z * (if w ∈ U then 1 else reflection)) = g

end TwistedTwo

open TwistedTwo

/-- The nonsplit orthogonal representative and the factors contributed by its geometry. -/
def TwistedTwoDatumStatement : Prop :=
  ∀ {W : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (U : Subgroup W), U.index = 2 → IsOpen (U : Set W) →
    ∀ R : SimpleTwist W 2, R.base = ⊤ → (∀ g, R.θ g = twist 2 ℂ g) →
    (∃ D : EndoscopicDatum R.L 1, Represents U R D) ∧
    ∀ D : EndoscopicDatum R.L 1, Represents U R D →
      D.IsElliptic ∧ centreH D = D.dual ∧
      (∀ g, g ∈ fixedH D ↔ g = 1 ∨ g = Doubling.graph R.θ (-1)) ∧
      barredCentreOrder D = 1 ∧ Doubling.graph R.θ reflection ∈ D.aut ∧
      Doubling.graph R.θ reflection ∉ D.outKernel ∧ Nat.card D.Out = 2

end Langlands.Stabilization.Coefficient
