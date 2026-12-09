import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs

/-!
# Twisted conjugacy of points of `U(n)` under `GL_n(ℂ)` and under `U(n)`

For `GL_n(ℂ)` and the involution `θ(g) = σ(g)⁻¹` of a Hermitian form `σ(X) = J X* J`, two
points of `U(n)` that are twisted conjugate under `GL_n(ℂ)` are twisted conjugate under
`U(n)`. This is one of the geometric inputs of the computation of the twisted orbital
integrals of Lefschetz functions (Clozel–Labesse 1999, p. 121, uses it for the twisted
classes it treats).
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.TraceFormula

set_option autoImplicit false

/-- **Twisted conjugacy in `U(n)`.** Let `σ(X) = J X* J` with `J` Hermitian and
`θ(g) = σ(g)⁻¹` (`σ.inverseUnits`). If `k, k' ∈ U(n)` and `k' = x⁻¹ k θ(x)` for some
`x ∈ GL_n(ℂ)`, then `k' = y⁻¹ k θ(y)` for some `y ∈ U(n)`. -/
def TwistedConjugacyInKStatement (n : ℕ) : Prop :=
  ∀ (σ : AlgebraInvolution ℝ (MatrixAlgebra n)) (J : Matrix (Fin n) (Fin n) ℂ), star J = J →
    (∀ X : MatrixAlgebra n, σ X () = J * star (X ()) * J) →
  ∀ k k' : ComplexGroup n, k ∈ (compactInvolution n).unitary →
    k' ∈ (compactInvolution n).unitary →
    IsTwistedConjugate ⊤ σ.inverseUnits k k' →
    IsTwistedConjugate (compactInvolution n).unitary σ.inverseUnits k k'

end Langlands.RealReductive
