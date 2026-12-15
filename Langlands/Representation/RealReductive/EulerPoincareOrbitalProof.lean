import Langlands.Representation.RealReductive.EulerPoincareOrbitalReductionProof
import Langlands.Representation.RealReductive.EulerPoincareFunctionProof
import Langlands.Representation.RealReductive.EulerPoincarePrincipleProof
import Langlands.Representation.RealReductive.KFiniteMultiplierProof
import Langlands.Representation.RealReductive.RegularizedMeasureOrbitalProof
import Langlands.Representation.RealReductive.NonEllipticFixedVectorProof
import Langlands.Representation.RealReductive.CompactSubgroupConjugateProof

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v w w₂

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Euler–Poincaré functions with the regular orbital integral formulas. -/
theorem eulerPoincareOrbital (R : RealReductiveGroup 𝔸 G) :
    EulerPoincareOrbitalStatement.{u, v, w, w₂} R := by
  let : MeasurableSpace (⊤ : Subgroup G) := borel _
  let : BorelSpace (⊤ : Subgroup G) := ⟨rfl⟩
  exact eulerPoincareOrbitalReduction R (eulerPoincareFunctionReduction R) (kFiniteMultiplier R)
    (eulerPoincarePrinciple R) (regularizedMeasureOrbital R)
    (nonEllipticFixedVector R) (compactSubgroupConjugate R)

end Langlands.RealReductive
