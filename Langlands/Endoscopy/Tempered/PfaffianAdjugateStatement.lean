import Langlands.Endoscopy.Tempered.PfaffianSumStatement
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Pfaffian adjugate identity for the trace gradient -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Matrix
open scoped Matrix.Norms.Elementwise

universe u v w

/-- A skew trace representative of the differential on skew directions
multiplies the skew input on either side to half the invariant times the identity. -/
def PfaffianAdjugateStatement : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [CharZero F]
    {ι : Type v} [Fintype ι] [DecidableEq ι] {J : Type w} [Fintype J]
    (e : J × Bool ≃ ι) (A H : Matrix ι ι F) (l : Matrix ι ι F →L[F] F),
    Aᵀ = -A → Hᵀ = -H → HasFDerivAt (pfaffianSum e) l A →
    (∀ Y : Matrix ι ι F, Yᵀ = -Y → l Y = trace (H * Y)) →
    H * A = (pfaffianSum e A / 2) • (1 : Matrix ι ι F) ∧
    A * H = (pfaffianSum e A / 2) • (1 : Matrix ι ι F)

end Langlands.Endoscopy.Tempered
