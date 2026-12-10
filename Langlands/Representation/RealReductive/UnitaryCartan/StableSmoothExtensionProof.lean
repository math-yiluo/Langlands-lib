import Langlands.Representation.RealReductive.UnitaryCartan.StableSmoothExtension
import Langlands.Representation.RealReductive.UnitaryCartan.StableClassExistenceProof
import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShiftProof
import Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurCompletenessProof
import Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurOrthogonalityProof
import Langlands.Representation.RealReductive.UnitaryCartan.TorusSchurDerivativeBoundProof

/-!
# Smooth extension of stable orbital integrals on the compact Cartan subgroup: proof

This file proves `UnitaryStableSmoothExtensionStatement` (Shelstad 1983, Lemma 2.9.2, for
`∏_{i ∈ ι} U(r_i, n - r_i)`) by supplying the five inputs of
`unitaryStableSmoothExtensionStatement_of`: the existence of stable class measures at regular
points, the Casimir shift of characters, and the completeness, orthogonality and polynomial growth
of the torus Schur functions.
-/

namespace Langlands.RealReductive

/-- **Smooth extension of stable orbital integrals on the compact Cartan subgroup**
(Shelstad 1983, Lemma 2.9.2, for products of unitary groups). -/
theorem unitaryStableSmoothExtension (ι : Type*) [Fintype ι] (n : ℕ) (p : ι → ℕ) :
    UnitaryStableSmoothExtensionStatement ι n p := by
  classical
  exact unitaryStableSmoothExtensionStatement_of (unitaryRegularStableClassMeasures ι n p)
    (unitaryCasimirShift p) (torusSchurCompleteness ι n) (torusSchurOrthogonality ι n)
    (torusSchurDerivativeBound ι n)

end Langlands.RealReductive
