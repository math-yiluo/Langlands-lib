import Langlands.Covering.KazhdanPatterson.KPComplexLongIntertwiningInjective
import Langlands.Covering.KazhdanPatterson.KPComplexLongIntertwiningSurjective
import Langlands.Covering.KazhdanPatterson.KPComplexJacquetWhittaker

/-!
# Parts (c) of Theorems I.6.4 and I.6.5 of Kazhdan and Patterson over `ℂ`

This module proves `KPComplexExceptionalWhittakerStatement`: for `m + 1 ≤ n` and exceptional
continuous characters `χ 0, …, χ m` of `ℂˣ`, the long intertwining integral converges absolutely
and is a bijection from the principal series of `χ` onto that of the reversed characters, and the
Jacquet integral is a nonzero continuous Whittaker functional spanning the continuous Whittaker
functionals.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open ComplexExceptional

/-- **Kazhdan–Patterson, Theorems I.6.4(c) and I.6.5(c), complex case.** -/
theorem kpComplexExceptionalWhittaker : KPComplexExceptionalWhittakerStatement := by
  intro m n hmn χ hχ hexc
  have hn : 0 < n := by omega
  exact fun μ hμ =>
    ⟨integrable_longIntertwining hχ hn hexc μ hμ, longIntertwining_mem hχ hn hexc μ hμ,
      longIntertwining_injective hχ hmn hexc μ hμ, longIntertwining_surjective hχ hmn hexc μ hμ,
      jacquetWhittaker hχ hn hexc μ hμ⟩

end Langlands.KazhdanPatterson
