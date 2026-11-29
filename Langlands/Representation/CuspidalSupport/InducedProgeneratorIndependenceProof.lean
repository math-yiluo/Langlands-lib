import Langlands.Representation.CuspidalSupport.InducedProgeneratorRankOneComparison

/-! # Independence of the induced progenerator (Renard VI.10.1) -/

universe u v

namespace Langlands.Aubert.General.RepresentedParabolic

/-- Normalized inductions of the norm-kernel summand induction for conjugate Levi
embeddings are isomorphic after transporting the Levi representation. -/
theorem inducedProgeneratorIndependence : InducedProgeneratorIndependenceStatement.{u, v} :=
  inducedProgeneratorIndependence_of_maximalOpposite
    (inducedProgeneratorMaximalOpposite_of_maximalLeviReducibility
      (maximalLeviReducibilityFromJointBasis.{u, max u v}
        BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence))

end Langlands.Aubert.General.RepresentedParabolic
