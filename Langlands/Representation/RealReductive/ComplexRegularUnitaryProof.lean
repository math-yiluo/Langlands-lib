import Langlands.Representation.RealReductive.ComplexRegularUnitaryExistence
import Langlands.Representation.RealReductive.ComplexUnitaryPrincipalSeriesModelProof

/-!
# Proof of `ComplexRegularUnitaryStatement`

For every `n` and every strictly decreasing `κ : Fin n → ℤ`, the unitary irreducible
representations of `GL_n(ℂ)` with the infinitesimal character of `(-w₀κ, κ)` exist, form one
unitary equivalence class, and are stable under `θ(g) = σ(g)⁻¹`.
-/

namespace Langlands.RealReductive

set_option autoImplicit false

/-- **`ComplexRegularUnitaryStatement n` holds for every `n`.** -/
theorem complexRegularUnitary (n : ℕ) : ComplexRegularUnitaryStatement n :=
  ComplexGroupGK.complexRegularUnitary_of_model complexUnitaryPrincipalSeriesModel n

end Langlands.RealReductive
