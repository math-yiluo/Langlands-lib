import Langlands.Endoscopy.Tempered.PfaffianSumStatement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # The extra even orthogonal centralizer direction -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Matrix
open scoped Matrix.Norms.Elementwise

universe u v

/-- The Pfaffian coordinate on matrices skew for `B` has a continuous,
equivariant trace gradient independent of the odd powers at a regular nilpotent. -/
def PfaffianDirectionStatement : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (m : ℕ) (e : Option (Fin m) × Bool ≃ ι)
    (B : Matrix ι ι F), Bᵀ = B → IsUnit B.det →
    let P := fun X : Matrix ι ι F => pfaffianSum e (B * X)
    ∃ Z : Matrix ι ι F → Matrix ι ι F, Continuous Z ∧ ∀ X : Matrix ι ι F,
      (∃ q : Matrix ι ι F →L[F] F, HasStrictFDerivAt P q X ∧
        ∀ Y : Matrix ι ι F, Yᵀ * B = -(B * Y) → q Y = trace (Z X * Y)) ∧
      (Z X)ᵀ * B = -(B * Z X) ∧
      (∀ c : F, c ≠ 0 → Z (c • X) = c ^ m • Z X) ∧
      (∀ g h : Matrix ι ι F, g * h = 1 → h * g = 1 → gᵀ * B * g = B → g.det = 1 →
        P (g * X * h) = P X ∧ Z (g * X * h) = g * Z X * h) ∧
      (Xᵀ * B = -(B * X) → Commute (Z X) X ∧
        (X ^ (2*m+1) = 0 → X ^ (2*m) ≠ 0 →
          LinearIndependent F (fun j : Option (Fin m) =>
            j.elim (Z X) (fun i => X ^ (2*i.val + 1)))))

end Langlands.Endoscopy.Tempered
