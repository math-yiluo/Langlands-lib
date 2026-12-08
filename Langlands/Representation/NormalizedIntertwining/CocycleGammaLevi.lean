import Langlands.Representation.NormalizedIntertwining.CocycleGammaSquareIntegrable
import Langlands.Representation.Shahidi.LeviPinnedLocalCoefficientStatements

/-! # Gamma composition for square-integrable blocks from Levi local coefficients -/

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- The pinned comparison of Levi-stabilized Shahidi local coefficients with pair gamma
factors implies the two-block gamma composition for irreducible admissible essentially
square-integrable blocks. -/
def SquareIntegrableGammaCompositionLeviReductionStatement : Prop :=
  Shahidi.LeviPinnedLocalCoefficientGammaStatement.{uF, max uF uV} →
    SquareIntegrableTwoBlockGammaCompositionStatement.{uF, uV}

end Langlands.NormalizedIntertwining
