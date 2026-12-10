import Langlands.Representation.Archimedean.ComplexJacquetTorus
import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.Pair
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

open Langlands.Archimedean Langlands.Shimura.ClozelRealPlace
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

/-- In the compact matrix model of `GL_n(ℂ)`, tangent curves have the
corresponding entrywise derivatives and skew exponentials supply tangent curves. -/
def ComplexCompactTangentComparisonStatement : Prop :=
  ∀ (n : ℕ) (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)),
    (∀ g, R.toUnits g = g) →
    ∀ (eK : R.maximalCompact ≃* Matrix.unitaryGroup (Fin n) ℂ),
    (∀ k, (eK k : Matrix (Fin n) (Fin n) ℂ) = matrixOf (k : ComplexGroup n)) →
    Continuous eK ∧ Continuous eK.symm ∧
    (∀ (γ : ℝ → R.maximalCompact) x, R.IsPairTangent γ x →
      ∃ Y : R.lieAlgebra, x = (1 : ℂ) ⊗ₜ[ℝ] Y ∧ eK (γ 0) = 1 ∧
        ∀ i j, HasDerivAt (fun t : ℝ => (eK (γ t) : Matrix (Fin n) (Fin n) ℂ) i j)
          ((Y : MatrixAlgebra n) () i j) 0) ∧
    ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (hY : star Y = -Y),
      ∃ X : R.lieAlgebra, (X : MatrixAlgebra n) () = Y ∧
        R.IsPairTangent (fun t => eK.symm (skewExp (t • Y) (star_real_smul_of_skew hY t)))
          ((1 : ℂ) ⊗ₜ[ℝ] X)

end Langlands.RealReductive
