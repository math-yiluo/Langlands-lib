import Langlands.Endoscopy.Tempered.PfaffianSumStatement
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! # Trace gradient of the paired alternating sum on skew directions -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Matrix
open scoped Matrix.Norms.Elementwise

universe u v

/-- The skew trace gradient is continuous, homogeneous and covariant, and
is nonzero on skew matrices of corank at most two. -/
def PfaffianGradientStatement : Prop :=
  ∀ {F : Type u} [NontriviallyNormedField F] [CompleteSpace F] [CharZero F]
    {ι : Type v} [Fintype ι] [DecidableEq ι] (m : ℕ) (e : Option (Fin m) × Bool ≃ ι),
    let P : Matrix ι ι F → F := pfaffianSum e
    ∃ H : Matrix ι ι F → Matrix ι ι F, Continuous H ∧ ∀ A : Matrix ι ι F,
      HasStrictFDerivAt P (fderiv F P A) A ∧ (H A)ᵀ = -H A ∧
      (∀ Y : Matrix ι ι F, Yᵀ = -Y → fderiv F P A Y = trace (H A * Y)) ∧
      (Aᵀ = -A → 2 * m ≤ A.rank → H A ≠ 0) ∧
      (∀ g : Matrix ι ι F, g.det = 1 → g * H (gᵀ * A * g) * gᵀ = H A) ∧
      (∀ c : F, c ≠ 0 → H (c • A) = c ^ m • H A)

end Langlands.Endoscopy.Tempered
