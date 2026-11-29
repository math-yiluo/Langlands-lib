import Langlands.AlgebraicGeometry.StrictBirationalGroupLawCartierDescentReduction
import Langlands.GroupScheme.Descent.DvrCartierComplementAmpleProof

/-! # Descent of solutions of strict birational group laws over DVRs -/

universe u

namespace Langlands.AlgebraicGeometry

/-- The solution over a strictly Henselian DVR descends to a solution over the
original DVR, with its strict law domain. -/
theorem strictBirationalGroupLawSolutionDescent :
    StrictBirationalGroupLawSolutionDescentStatement.{u} :=
  strictBirationalGroupLawSolutionDescent_of_cartierComplementAmple
    Langlands.GroupScheme.Descent.dvrCartierComplementAmple

end Langlands.AlgebraicGeometry
