import Langlands.Global.AdelicIwasawaFiniteSmoothnessProof
import Langlands.Global.AdelicParabolicSliceAutomorphyReduction

/-! # The slice criterion for automorphy

Smoothness along an Iwasawa subgroup supplies the analytic premise of the
reduction of the normalized Levi slice criterion. -/

set_option autoImplicit false

namespace Langlands.Global

/-- The sufficient direction of the normalized Levi slice criterion for automorphy on
`U_J(𝔸) M_J(F) \ G(𝔸)`, with archimedean smoothness deduced from the slices. -/
theorem parabolicSliceAutomorphyCriterion : ParabolicSliceAutomorphyCriterionStatement :=
  parabolicSliceAutomorphyCriterionReduction IwasawaFiniteSmoothness.iwasawaFiniteSmoothness.{0}

end Langlands.Global
