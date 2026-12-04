import Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement
import Langlands.Correspondence.Laumon.UnramifiedLineGeometricPointStatement
import Langlands.Correspondence.Laumon.PointUnitScalarStatement

/-!
# The unramified line on the strict charts: the reduction to the line on points

`UnramifiedStrictLineStatement` of `Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement`
asserts three facts about the complex `unramifiedLineComplex ℓ χ` of the arithmetic unramified line
of a character `χ`: it is dualizable, its pullback to every strict chart is trivial, and the
arithmetic action of `σ` on its special restriction acts on the stalk cohomology at the lift of a
rational point by `χ(σ')`. This module states that the second and third facts follow from three
statements about points:

* `UnramifiedLineGeometricTrivialStatement`: the line becomes trivial over every separably closed
  field;
* `UnramifiedLineResidueScalarStatement`: on the strict residue field, the residue automorphism of
  `σ` acts on the trivialized line by `χ(σ')` in degree zero;
* `PointUnitScalarStatement`: an endomorphism of the unit on a point acting by a scalar in degree
  zero acts by that scalar on every stalk cohomology module of every complex.

Laumon (1987), (2.1.2)–(2.1.2.1) and (2.5.2), printed pp. 152 and 165; Henniart (1988), §4.3.
-/

noncomputable section

universe u

namespace Langlands.Henniart.Laumon

/-- **The unramified line on the strict charts from the line on points**:
`UnramifiedLineGeometricTrivialStatement`, `UnramifiedLineResidueScalarStatement` and
`PointUnitScalarStatement` imply `UnramifiedStrictLineStatement`, in the same universe `u`. -/
def UnramifiedStrictLineReductionStatement : Prop :=
  UnramifiedLineGeometricTrivialStatement.{u} → UnramifiedLineResidueScalarStatement.{u} →
    PointUnitScalarStatement.{u} → UnramifiedStrictLineStatement.{u}

end Langlands.Henniart.Laumon
