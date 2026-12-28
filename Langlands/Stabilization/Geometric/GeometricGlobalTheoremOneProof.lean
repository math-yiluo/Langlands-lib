import Langlands.Stabilization.Geometric.GeometricGlobalTheoremOne
import Langlands.Stabilization.Geometric.CoefficientRecursionProof
import Langlands.Stabilization.Geometric.CoefficientRangeProof
import Langlands.Stabilization.Geometric.UnipotentVanishingProof
import Langlands.Stabilization.Geometric.HeckeCoefficientComparisonProof
import Langlands.Stabilization.Geometric.InvariantGenerationProof
import Langlands.Stabilization.Geometric.UnipotentReturnProof
import Langlands.Stabilization.Geometric.UnipotentTestReturnProof
import Langlands.Stabilization.Geometric.LeviRearrangementProof
import Langlands.Stabilization.Geometric.UnramifiedLeviSplittingProof
import Langlands.Stabilization.Geometric.RegularOrbitTranslationProof

/-! # Geometric Global Theorem 1 at the original set of places -/

universe u v w r

namespace Langlands.Stabilization.Geometric

/-- The unipotent comparison and the elliptic comparison on admissible elements,
including the return from one good finite place in the archimedean case. -/
theorem geometricGlobalTheoremOne : GeometricGlobalTheoremOneStatement.{u,v,w,r} :=
  geometricGlobalTheoremOne_of coefficientRecursion coefficientRange unipotentVanishing
    heckeCoefficientComparison invariantGeneration unipotentReturn unipotentTestReturn
    leviRearrangement unramifiedLeviSingle regularOrbitTranslation

end Langlands.Stabilization.Geometric
