import Langlands.Representation.CuspidalSupport.BernsteinCuspidalSupportFiniteFibreReduction
import Langlands.Representation.CuspidalSupport.BernsteinSupercuspidalInductionBoundsProof

/-! # Renard VI.7.1, Proposition

The cuspidal support map of the standard family is surjective with finite fibres: the
conditional reduction `bernsteinCuspidalSupportFiniteFibre_of_inductionBounds` applied to the
length bound of Renard VI.5.4, `bernsteinSupercuspidalInductionBounds`, at the carrier universe
`max uF uV`.
-/

namespace Langlands.CuspidalSupport

universe uF uV

/-- Renard VI.7.1, Proposition: for every cuspidal datum `a` of a standard family, some
irreducible representation has cuspidal support `a`, and finitely many representations
represent, up to isomorphism, every irreducible representation whose cuspidal support is a
datum associated to `a`. -/
theorem bernsteinCuspidalSupportFiniteFibre :
    BernsteinCuspidalSupportFiniteFibreStatement.{uF, uV} :=
  bernsteinCuspidalSupportFiniteFibre_of_inductionBounds
    bernsteinSupercuspidalInductionBounds.{uF, max uF uV}

end Langlands.CuspidalSupport
