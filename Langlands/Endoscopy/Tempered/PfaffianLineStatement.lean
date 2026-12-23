import Langlands.Endoscopy.Tempered.PfaffianSumStatement
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # A line transverse to the Pfaffian fiber -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped Matrix

universe u v

/-- In corank at most two one skew direction increments the unnormalized
Pfaffian exactly by the line parameter. -/
def PfaffianLineStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {ι : Type v} [Fintype ι] [DecidableEq ι]
    (m : ℕ) (e : Option (Fin m) × Bool ≃ ι) (A : Matrix ι ι F),
    Aᵀ = -A → 2 * m ≤ A.rank →
    ∃ Y : Matrix ι ι F, Yᵀ = -Y ∧
      ∀ t : F, pfaffianSum e (A + t • Y) = pfaffianSum e A + t

end Langlands.Endoscopy.Tempered
