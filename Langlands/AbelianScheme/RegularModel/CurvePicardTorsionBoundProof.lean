import Langlands.AbelianScheme.RegularModel.CurveNormalizationMulticross
import Langlands.AbelianScheme.RegularModel.CurvePicardTorsionBoundAssembly

/-! # Picard torsion and multicross singularities of proper curves -/

universe u

namespace Langlands.AbelianScheme

/-- The arithmetic and geometric genera bound the rank of invertible-prime Picard
torsion. For a reduced connected proper curve of dimension one over an algebraically
closed field, equality holds exactly when every point is smooth or multicross. -/
theorem curvePicardTorsionBound : CurvePicardTorsionBoundStatement.{u} := by
  apply curvePicardTorsionBound_of_affineBranchCriterion
  intro k hk hk' X p hp hr hc hfp hdim x hx hcl U hU hxU hisol
  haveI : AlgebraicGeometry.IsLocallyNoetherian X := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian p
  exact affineBranchDiagonal_iff_isMulticrossPoint p hdim.le x hx hcl hU hxU hisol

end Langlands.AbelianScheme
