import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CurveDifferentialsDifferent
import Langlands.Correspondence.Laumon.CurveRiemannHurwitzOfDifferentials
import Langlands.Correspondence.Laumon.TameCurveDifferent

/-!
# The Riemann–Hurwitz formula with the different

For a finite generically separable morphism of smooth proper geometrically connected integral
curves over a perfect field, the genus formula follows by taking degrees in the comparison
of the differential line bundles. The coefficients of the different divisor give the
residue-degree weighted sum. Over an algebraically closed field the sum is the divisor degree,
and in the tame case the local different exponent is the ramification index minus one.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- The genus formula with the different divisor, including its algebraically closed and tame
forms. This is the Hurwitz formula used in Raynaud, Séminaire Bourbaki 286, §4, proof of Lemme 1,
with the sign of the different term corrected, and Serre, *Local Fields*, III §6, Prop. 13 for
the tame different. -/
theorem curveRiemannHurwitzDifferent : CurveRiemannHurwitzDifferentStatement.{u} :=
  curveRiemannHurwitzDifferentStatement_of_curveDifferentialsDifferentStatement
    curveDifferentialsDifferentStatement.{u} tameCurveDifferentStatement.{u}

end Langlands.Henniart.Laumon
