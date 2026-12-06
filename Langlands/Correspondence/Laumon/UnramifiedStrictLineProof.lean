import Langlands.Correspondence.Laumon.UnramifiedStrictLineReductionProof
import Langlands.Correspondence.Laumon.UnramifiedLineGeometricTrivialProof
import Langlands.Correspondence.Laumon.UnramifiedLineResidueScalar
import Langlands.Correspondence.Laumon.PointUnitScalarProof

/-!
# The unramified line on the strict charts

This module proves `UnramifiedStrictLineStatement` (module
`Langlands.Correspondence.Laumon.VanishingBaseLineReductionStatement`; Laumon (1987), (2.5.2)):
the complex of the unramified line of an unramified character `χ` is dualizable, its pullback
to every strict chart over the end trait is the unit, and for every trivialization the
arithmetic action of `σ'` on its special restriction multiplies the stalk cohomology at the
lift of every rational point by `χ(σ')`.

The proof applies the implication `unramifiedStrictLineReduction` to its three inputs: the line
is trivial over separably closed fields (`unramifiedLineGeometricTrivial`), the residue Galois
automorphism acts on the trivialized line by `χ(σ')` (`unramifiedLineResidueScalar`), and an
endomorphism of the unit at a point acts on stalk cohomology by its scalar
(`pointUnitScalarAction`).
-/

noncomputable section

universe u

namespace Langlands.Henniart.Laumon

/-- **The unramified line on the strict charts** (Laumon (1987), (2.5.2)). The unramified line
complex of `χ` is dualizable, trivial on every strict chart over the end trait, and the
arithmetic action of `σ'` on its special restriction acts on the stalk cohomology at the lift
of every rational point by `χ(σ')`. -/
theorem unramifiedStrictLine : UnramifiedStrictLineStatement.{u} :=
  unramifiedStrictLineReduction unramifiedLineGeometricTrivial unramifiedLineResidueScalar
    pointUnitScalarAction

end Langlands.Henniart.Laumon
