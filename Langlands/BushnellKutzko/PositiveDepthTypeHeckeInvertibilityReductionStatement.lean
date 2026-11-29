import Langlands.BushnellKutzko.PositiveDepthTypeHeckeInvertibilityStatement
import Langlands.BushnellKutzko.PositiveDepthTypeIntertwiningDimensionStatement
import Langlands.BushnellKutzko.PositiveDepthTypeHeckeFactorizationStatement

/-! # Invertibility of the Hecke kernels of a simple type of kind (a) from the dimension and
factorization properties -/

namespace Langlands.BushnellKutzko

universe uF uρ

/-- **Reduction of BK93 (5.6.6) to (5.6.15) and (5.5.11).** If the intertwining spaces of a
simple type of kind (a) at elements of `B_β^×` have dimension at most one
(`PositiveDepthTypeIntertwiningDimensionStatement`) and the intertwining double cosets factor
along involutions as in `PositiveDepthTypeHeckeFactorizationStatement`, then the Hecke kernels
supported on one double coset `J x⁻¹ J`, `x ∈ B_β^×`, are invertible
(`PositiveDepthTypeHeckeInvertibilityStatement`). -/
def PositiveDepthTypeHeckeInvertibilityReductionStatement : Prop :=
  PositiveDepthTypeIntertwiningDimensionStatement.{uF, uρ} →
    PositiveDepthTypeHeckeFactorizationStatement.{uF, uρ} →
      PositiveDepthTypeHeckeInvertibilityStatement.{uF, uρ}

end Langlands.BushnellKutzko
