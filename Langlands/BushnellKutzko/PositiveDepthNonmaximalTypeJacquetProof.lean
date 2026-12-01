import Langlands.BushnellKutzko.NonmaximalSimpleTypeJacquetStatement
import Langlands.BushnellKutzko.PositiveDepthNonmaximalTypeJacquetReduction
import Langlands.BushnellKutzko.PositiveDepthTypeHeckeInjectivityProof

/-! # Jacquet nonvanishing for a non-maximal simple type of kind (a) -/

namespace Langlands.BushnellKutzko

universe uF uρ uπ

/-- **BK93 (7.3.2), first remark, and (7.3.6)(i), kind (a).** A smooth representation of
`GL_n(F)` containing a simple type of kind (a) whose centralizer order has period
`e(𝔅_β | 𝔬_E) ≥ 2` has nonzero coinvariants along the unipotent radical of a conjugate of a
proper block parabolic subgroup. The Hecke operators of the type are injective on
`Hom_J(ρ, π)` (a consequence of BK93 (5.6.6)), and the reduction turns this injectivity into
the Jacquet nonvanishing. -/
theorem positiveDepthNonmaximalTypeJacquet :
    PositiveDepthNonmaximalTypeJacquetStatement.{uF, uρ, uπ} :=
  positiveDepthNonmaximalTypeJacquetReduction positiveDepthTypeHeckeInjectivity

end Langlands.BushnellKutzko
